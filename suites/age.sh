#!/usr/bin/env bash
# Age a server. What it has been through counts in requests, forks and
# checkpoints, not in days, so all of them come as fast as they can: small
# requests of many kinds, sandboxes forked and dropped, streams. The server is
# never restarted. After a round all that was made in it is removed, and what
# the server holds has to be back where it was.
#
#   sudo suites/age.sh <firnfs binary> [seconds] [seed]
. "$(dirname "$0")/rig.sh"

ltp=$(fstests)/ltp
end=$((SECONDS + ${2:-900})) seed=${3:-$RANDOM}
rig "$1" 8G device
echo "seed $seed"

# what every sandbox starts from: 2,000 files in 40 directories
for dir in $(seq 40); do
    mkdir "$vol/$dir"
    for file in $(seq 50); do
        head -c $((RANDOM % 12000)) /dev/urandom >"$vol/$dir/$file"
    done
done
sync -f "$vol"
"$firnfs" seal "$top" 1
work_in=$top/$("$firnfs" fork "$top" 1)

sandboxes() {
    local until=$((SECONDS + 30)) box n=0
    while [ "$SECONDS" -lt "$until" ]; do
        box=$("$firnfs" fork "$top" 1)
        cp -r "$top/$box/$((RANDOM % 40 + 1))" "$top/$box/new"
        rm -r "${top:?}/$box/$((RANDOM % 40 + 1))"
        echo changed >>"$top/$box/new/1"
        "$firnfs" drop "$top" "$box"
        n=$((n + 1))
    done
    echo "$n" >"$work/boxes.log"
}

streams() {
    local until=$((SECONDS + 30))
    while [ "$SECONDS" -lt "$until" ]; do
        dd if=/dev/zero of="$work_in/stream" bs=1M count=$((RANDOM % 200)) conv=notrunc status=none
        sleep 4
    done
}

round() {
    mkdir "$work_in/stress"
    "$ltp/fsstress" -d "$work_in/stress" -n 100000 -p 4 -s "$seed" -f setxattr=5 -f fsync=1 \
        >"$work/stress.log" 2>&1 &
    local stress=$!
    sandboxes &
    local boxes=$!
    streams
    wait "$boxes"
    kill "$stress" 2>/dev/null || true
    wait "$stress" || true
    find "$work_in" -mindepth 1 -maxdepth 1 \( -name stress -o -name stream \) -exec rm -r {} +
    sync -f "$work_in"
    # a second without changes, and freed memory goes back to the system
    sleep 2
}

# descriptors the server keeps. over io_uring a queue thread reads its own
# state from /proc every 25 ms, and one look in 1,300 sees that file open
kept() {
    for _ in 1 2 3; do ls "/proc/$server/fd" | wc -l; done | sort -n | head -n 1
}

# free blocks, descriptors, threads, MiB of memory
holds() {
    echo "$(stat -f -c %f "$work_in") $(kept) $(ls "/proc/$server/task" | wc -l)" \
        "$(awk '/VmRSS/ { print int($2 / 1024) }' "/proc/$server/status")"
}

requests() {
    "$firnfs" stats "$top" | awk '$1 != "request" && $1 != "checkpoint" { n += $2 } END { print n + 0 }'
}

round
read -r blocks files threads memory <<<"$(holds)"
rounds=1 boxes=$(cat "$work/boxes.log")
while [ "$SECONDS" -lt "$end" ]; do
    seed=$((seed + 1))
    round
    rounds=$((rounds + 1)) boxes=$((boxes + $(cat "$work/boxes.log")))
    # the kernel lets go of removed files a moment later
    for _ in $(seq 50); do
        read -r blocks_now files_now threads_now memory_now <<<"$(holds)"
        [ "$blocks_now" = "$blocks" ] && break
        sleep 0.2
    done
    echo "$rounds rounds, $(requests) requests, $boxes sandboxes: $blocks_now blocks free," \
        "$files_now descriptors, $threads_now threads, $memory_now MiB"
    # memory held says little of memory in use: fragments alone made it four
    # times as much in 24 rounds. this sees megabytes leaked a round, not less
    if [ "$blocks_now" != "$blocks" ] || [ "$files_now" -gt "$files" ] ||
        [ "$threads_now" -gt "$threads" ] || [ "$memory_now" -gt $((4 * memory + 256)) ]; then
        fail "round $rounds: $blocks_now blocks free, $files_now descriptors, $threads_now threads, $memory_now MiB." \
            "after the first: $blocks, $files, $threads, $memory"
    fi
done
"$firnfs" check "$top"
unmount
serve
"$firnfs" check "$top"
