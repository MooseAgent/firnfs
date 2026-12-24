#!/usr/bin/env bash
# fsstress and fsx side by side, round after round. fsx knows what each byte
# should be. In every second round the server is upgraded all the while, which
# neither may notice. After a round the filesystem is unmounted, or its server
# killed once the kernel and a commit have everything, and every name,
# attribute and byte has to be as before.
#
#   sudo suites/soak.sh <firnfs binary> [seconds] [seed]
. "$(dirname "$0")/rig.sh"

ltp=$(fstests)/ltp
end=$((SECONDS + ${2:-600})) seed=${3:-$RANDOM}
rig "$1" 4G device
echo "seed $seed"

# fsx: the flags turn off what firnfs refuses
round() {
    "$ltp/fsstress" -d "$vol/stress" -n 3000 -p 3 -s "$seed" \
        -f setxattr=5 -f fsync=1 -f dread=4 -f dwrite=4 >"$work/stress.log" 2>&1 &
    local stress=$!
    "$ltp/fsx" -q -N 8000 -S "$seed" -l 900000 -o 131072 -C -I -E -B -0 -J -F \
        "$vol/fsx" >"$work/fsx.log" 2>&1 || { tail -40 "$work/fsx.log"; fail "fsx, seed $seed"; }
    wait "$stress" || true
    rm -f "$vol"/fsx*
}

upgrades() {
    while "$firnfs" upgrade "$top"; do
        sleep 0.$((RANDOM % 10))
    done
}

# state <file>: access times are left out, they move as files are read
state() {
    (cd "$vol" && {
        find . -printf '%p %y %s %m %U %G %n %T@ %C@ %l\n' | sort
        find . -type f -print0 | sort -z | xargs -0 -r md5sum
    }) >"$work/$1.log"
}

rounds=0
mkdir "$vol/stress"
while [ "$SECONDS" -lt "$end" ]; do
    if [ $((rounds % 2)) = 0 ]; then
        round
    else
        upgrades 2>"$work/upgrades.log" &
        upgrading=$!
        round
        # still at it: none failed
        kill "$upgrading" || { cat "$work/upgrades.log"; fail "an upgrade, seed $seed"; }
        wait "$upgrading" || true
    fi
    state before
    if [ $((rounds % 2)) = 0 ]; then
        unmount
    else
        sync -f "$vol"
        # the server commits within 50 ms
        sleep 0.2
        kill_server
    fi
    serve
    state after
    diff "$work/before.log" "$work/after.log" >"$work/diff.log" || {
        head -40 "$work/diff.log"
        fail "seed $seed: the tree is not as it was"
    }
    "$firnfs" check "$top" >/dev/null
    # start over before the image is full
    [ "$(df --output=pcent "$vol" | tail -1 | tr -dc 0-9)" -lt 50 ] ||
        find "$vol/stress" -mindepth 1 -delete
    rounds=$((rounds + 1)) seed=$((seed + 1))
done
echo "$rounds rounds"
