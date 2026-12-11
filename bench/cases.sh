#!/usr/bin/env bash
# Work people pay for, on firnfs and beside it on ext4. See docs/performance.md.
#
#   sudo bench/cases.sh <firnfs binary> [mount options]
#
# Prints markdown. Needs git, make, cc, rg, python3, PostgreSQL, loop mounts.
# SIZE: both images. SCALE: pgbench scale of the test database.
# COUNT: sandboxes and tests. BENCH_DIR: scratch, removed on exit.
set -euo pipefail

firnfs=$(realpath "$1")
shift
options=("$@")
size=${SIZE:-8G} scale=${SCALE:-20} count=${COUNT:-20}
cache=${BENCH_CACHE:-$HOME/.cache/firnfs-bench}
work=$(mktemp -d "${BENCH_DIR:-/var/tmp}/firnfs-bench.XXXXXX")
ref=$work/ext4 mnt=$work/firnfs sock=$work/sock
pg=$(dirname "$(ls /usr/lib/postgresql/*/bin/pg_ctl | tail -1)")
jobs=$(nproc)

cleanup() {
    set +e
    pkill -u postgres -f "$work" && sleep 1
    rm -f "$work/busy"
    mountpoint -q "$mnt" && fusermount3 -u "$mnt"
    mountpoint -q "$ref" && umount "$ref"
    wait
    # never reach into a filesystem that would not unmount
    mountpoint -q "$mnt" || mountpoint -q "$ref" || rm -rf --one-file-system "$work"
}
trap cleanup EXIT

now() { date +%s.%N; }
calc() { bc -l <<<"$1"; }

# output only on failure
quiet() { "$@" >"$work/out" 2>&1 || { cat "$work/out" >&2; exit 1; }; }

# seconds
timed() {
    local start
    start=$(now)
    quiet "$@"
    calc "$(now) - $start"
}

# requests the mount has answered
served() { "$firnfs" stats "$mnt" | awk 'NR > 1 { n += $(NF - 2) } END { print n + 0 }'; }

serve() {
    "$firnfs" mount "$work/firnfs.img" "$mnt" "${options[@]}" &
    until mountpoint -q "$mnt"; do sleep 0.05; done
}

# both filesystems forget what they cached. the images stay in memory
remount() {
    fusermount3 -u "$mnt"
    wait
    serve
    umount "$ref"
    mount -o loop "$work/ext4.img" "$ref"
}

# same command on both, charged for its sync
row() {
    local name=$1 a b before asked
    shift
    a=$(timed "$@" "$ref")
    before=$(served)
    b=$(timed "$@" "$mnt/1")
    asked=$(($(served) - before))
    printf '| %s | %.2f | %.2f | %.2f | %d | %.0f |\n' \
        "$name" "$a" "$b" "$(calc "$b / $a")" "$asked" "$(calc "$asked / $b")"
}

clone() { git clone -q "file://$cache/redis" "$1/redis" && sync -f "$1"; }
status() { git -C "$1/redis" status -s; }
search() { rg -c --no-messages client "$1/redis"; }
switch() {
    git -C "$1/redis" checkout -q HEAD~30 && git -C "$1/redis" checkout -q - && sync -f "$1"
}
# no link-time optimizer: the build is to load the filesystem
build() { make -C "$1/redis" -j"$jobs" MALLOC=libc OPTIMIZATION=-O1 && sync -f "$1"; }
rebuild() { touch "$1/redis/src/server.c" && build "$1"; }
copy() { cp -a "$1/redis" "$1/copy" && sync -f "$1"; }
remove() { rm -r "$1/copy" && sync -f "$1"; }
unpack() { mkdir "$1/unpacked" && tar -xf "$cache/redis.tar" -C "$1/unpacked" && sync -f "$1"; }
packed() { rm -r "$1/unpacked"; }
# one commit, one fsync, per insert
inserts() {
    python3 -I - "$1/inserts.db" <<'EOF'
import sqlite3, sys
db = sqlite3.connect(sys.argv[1])
db.execute("pragma synchronous = full")
db.execute("create table t (k integer primary key, v blob)")
for k in range(2000):
    db.execute("insert into t values (?, ?)", (k, b"x" * 200))
    db.commit()
EOF
}

as_pg() { setpriv --reuid=postgres --regid=postgres --init-groups "$@"; }
sql() { as_pg "$pg/psql" -qAt -h "$sock" -p "$1" -d "$2" -c "$3"; }
pg_start() {
    as_pg "$pg/pg_ctl" -D "$1" -w -l "$sock/log" start \
        -o "-p $2 -c unix_socket_directories=$sock -c listen_addresses=''"
}
pg_stop() { as_pg "$pg/pg_ctl" -D "$1" -w -m fast stop; }
fixture() {
    install -d -o postgres -g postgres "$1/pg"
    as_pg "$pg/initdb" -D "$1/pg" -A trust
    pg_start "$1/pg" "$2"
    as_pg "$pg/createdb" -h "$sock" -p "$2" fixture
    as_pg "$pg/pgbench" -h "$sock" -p "$2" -i -q -s "$scale" fixture
    sql "$2" fixture checkpoint
}
# transactions per second
rate() {
    as_pg "$pg/pgbench" -h "$sock" -p "$1" -n -c 4 -T 10 "${@:2}" fixture |
        awk '/^tps/ { printf "%.0f", $3 }'
}
change="update pgbench_accounts set abalance = 1 where aid = 1"

mkdir -p "$cache" "$ref" "$mnt"
chmod 755 "$work"
install -d -o postgres -g postgres "$sock"
if [ ! -d "$cache/redis" ]; then
    git -c advice.detachedHead=false clone -q --depth 60 -b 7.2.4 https://github.com/redis/redis "$cache/redis"
    git -C "$cache/redis" archive --prefix=redis/ -o "$cache/redis.tar" HEAD
fi
fallocate -l "$size" "$work/ext4.img"
mkfs.ext4 -q -E lazy_itable_init=0,lazy_journal_init=0 "$work/ext4.img"
mount -o loop "$work/ext4.img" "$ref"
"$firnfs" mkfs "$work/firnfs.img" "$size"
serve

uring=/sys/module/fuse/parameters/enable_uring
echo "Linux $(uname -r), $jobs cores, firnfs ${options[*]:-with no options}," \
    "io_uring $(cat $uring 2>/dev/null || echo absent)."
echo
echo "### Everyday work"
echo
echo "| Work | ext4 (s) | firnfs (s) | Ratio | Requests | Requests/s |"
echo "| --- | --- | --- | --- | --- | --- |"
row "Clone a repository" clone
# git rereads a file as new as its index. let that pass
sleep 1.1
quiet status "$ref"
quiet status "$mnt/1"
remount
row "\`git status\`, after remount" status
row "\`git status\`, again" status
remount
row "Search every file, after remount" search
row "Search every file, again" search
row "Check out another commit and back" switch
row "Build" build
row "Rebuild after one change" rebuild
row "Copy the built tree" copy
row "Remove the copy" remove
row "Unpack an archive" unpack
packed "$ref" && packed "$mnt/1"
row "2,000 SQLite inserts, each synced" inserts

echo
echo "### A database"
echo
data=$("$firnfs" fork "$mnt" 0)
quiet fixture "$ref" 5001
quiet fixture "$mnt/$data" 5002
echo "| Work | ext4 | firnfs | Ratio |"
echo "| --- | --- | --- | --- |"
for kind in "Writes:" "Reads:-S"; do
    a=$(rate 5001 ${kind#*:})
    b=$(rate 5002 ${kind#*:})
    printf '| %s transactions per second | %d | %d | %.2f |\n' "${kind%:*}" "$a" "$b" "$(calc "$b / $a")"
done

echo
echo "### A fresh database for every test"
echo
# what teams do today: copy a template inside one server
template() {
    for ((i = 0; i < count; i++)); do
        as_pg "$pg/createdb" -h "$sock" -p "$1" -T fixture "test$i"
        sql "$1" "test$i" "$change"
        as_pg "$pg/dropdb" -h "$sock" -p "$1" "test$i"
    done
}
# a fork of the whole server's files, and a server on it
forked() {
    local vol
    for ((i = 0; i < count; i++)); do
        vol=$("$firnfs" fork "$mnt" "$data")
        pg_start "$mnt/$vol/pg" 5003
        sql 5003 fixture "$change"
        pg_stop "$mnt/$vol/pg"
        "$firnfs" drop "$mnt" "$vol"
    done
}
a=$(timed template 5001)
b=$(timed template 5002)
quiet pg_stop "$ref/pg"
quiet pg_stop "$mnt/$data/pg"
sync -f "$mnt/$data"
"$firnfs" seal "$mnt" "$data"
c=$(timed forked)
bytes=$(du -sb "$ref/pg/base" | cut -f1)
echo "Fixture of $((bytes >> 20)) MiB. Seconds per test: reset, one update, discard."
echo
echo "| Reset | Seconds per test |"
echo "| --- | --- |"
printf '| Template copy, on ext4 | %.3f |\n' "$(calc "$a / $count")"
printf '| Template copy, on firnfs | %.3f |\n' "$(calc "$b / $count")"
printf '| Fork and start a server, on firnfs | %.3f |\n' "$(calc "$c / $count")"

echo
echo "### A sandbox from a prepared environment"
echo
# environment: the built tree. one change, one result per sandbox
result() { status "$1" && rebuild "$1"; }
copies() { for ((i = 0; i < count; i++)); do cp -a "$ref/redis" "$ref/box$i"; done && sync -f "$ref"; }
copies_work() { for ((i = 0; i < count; i++)); do mkdir "$ref/at$i" && mv "$ref/box$i" "$ref/at$i/redis" && result "$ref/at$i"; done; }
copies_gone() { rm -r "$ref"/at* && sync -f "$ref"; }
sync -f "$mnt/1"
"$firnfs" seal "$mnt" 1
forks() { for ((i = 0; i < count; i++)); do "$firnfs" fork "$mnt" 1 >>"$work/forks"; done; }
forks_work() { while read -r vol; do result "$mnt/$vol"; done <"$work/forks"; }
forks_gone() { while read -r vol; do "$firnfs" drop "$mnt" "$vol"; done <"$work/forks"; }
a1=$(timed copies)
a2=$(timed copies_work)
used=$(du -sb "$ref/at0" | cut -f1)
a3=$(timed copies_gone)
b1=$(timed forks)
b2=$(timed forks_work)
changed=$("$firnfs" usage "$mnt" "$(head -1 "$work/forks")" | awk '{ print $NF }')
b3=$(timed forks_gone)
echo "| Per sandbox | Copy on ext4 | Fork on firnfs |"
echo "| --- | --- | --- |"
printf '| Make it (ms) | %.1f | %.2f |\n' "$(calc "1000 * $a1 / $count")" "$(calc "1000 * $b1 / $count")"
printf '| Status, one change, rebuild (s) | %.2f | %.2f |\n' "$(calc "$a2 / $count")" "$(calc "$b2 / $count")"
printf '| Space (MiB) | %.1f | %.1f |\n' "$(calc "$used / 1048576")" "$(calc "$changed / 1048576")"
printf '| Discard it (ms) | %.1f | %.2f |\n' "$(calc "1000 * $a3 / $count")" "$(calc "1000 * $b3 / $count")"

echo
echo "### A quiet sandbox beside a busy one"
echo
# milliseconds: median and 99th percentile of 200 `git status`
latency() {
    python3 -I - "$1/redis" <<'EOF'
import subprocess, sys, time
took = []
for _ in range(200):
    start = time.perf_counter()
    subprocess.run(["git", "-C", sys.argv[1], "status", "-s"], stdout=subprocess.DEVNULL, check=True)
    took.append(1000 * (time.perf_counter() - start))
took.sort()
print(f"{took[100]:.1f} | {took[197]:.1f}")
EOF
}
busy() { while [ -e "$work/busy" ]; do unpack "$1" && packed "$1"; done; }
beside() {
    local calm=$1 noisy=$2 alone pid
    status "$calm" >/dev/null
    alone=$(latency "$calm")
    touch "$work/busy"
    busy "$noisy" >/dev/null 2>&1 &
    pid=$!
    sleep 0.5
    echo "$alone | $(latency "$calm")"
    rm "$work/busy"
    wait "$pid"
}
mkdir "$ref/quiet" "$ref/noisy"
cp -a "$ref/redis" "$ref/quiet/redis"
one=$("$firnfs" fork "$mnt" 1) two=$("$firnfs" fork "$mnt" 1)
echo "| \`git status\` (ms) | Median alone | 99th alone | Median beside | 99th beside |"
echo "| --- | --- | --- | --- | --- |"
echo "| ext4 | $(beside "$ref/quiet" "$ref/noisy") |"
echo "| firnfs | $(beside "$mnt/$one" "$mnt/$two") |"
