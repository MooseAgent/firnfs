#!/usr/bin/env bash
# Small-file operations one at a time, on firnfs and on ext4 beside it,
# with the requests each one sends. See docs/performance.md.
#
#   sudo bench/small.sh <firnfs binary> [mount options]
#
# Prints markdown. Needs cc and loop mounts. COUNT: files.
# BENCH_DIR: scratch, removed on exit. PIN: a command put before the
# benchmark, such as "taskset -c 0".
set -euo pipefail

firnfs=$(realpath "$1")
shift
count=${COUNT:-20000}
work=$(mktemp -d "${BENCH_DIR:-/var/tmp}/firnfs-small.XXXXXX")
ref=$work/ext4 mnt=$work/firnfs

cleanup() {
    set +e
    mountpoint -q "$mnt" && fusermount3 -u "$mnt"
    mountpoint -q "$ref" && umount "$ref"
    wait
    mountpoint -q "$mnt" || mountpoint -q "$ref" || rm -rf --one-file-system "$work"
}
trap cleanup EXIT

cc -O2 -o "$work/small" "$(dirname "$0")/small.c"
mkdir "$ref" "$mnt"
truncate -s 2G "$work/ext4.img"
mkfs.ext4 -q -F "$work/ext4.img"
mount -o loop "$work/ext4.img" "$ref"
"$firnfs" mkfs "$work/firnfs.img" 2G --sparse >/dev/null
"$firnfs" mount "$work/firnfs.img" "$mnt" "$@" &
until [ -d "$mnt/1" ]; do sleep 0.1; done
mkdir "$ref/d" "$mnt/1/d"

# requests of at least one in twenty operations, as name x count
requests() {
    "$firnfs" stats "$mnt" >"$work/now"
    [ -f "$work/before" ] && awk -v n="$count" '
        NR == FNR { if (FNR > 1) was[$1] = $2; next }
        FNR > 1 && ($2 - was[$1]) * 20 >= n { printf "%s%s x %.0f", sep, $1, ($2 - was[$1]) / n; sep = ", " }
    ' "$work/before" "$work/now"
    mv "$work/now" "$work/before"
}

echo "| Operation | firnfs | ext4 | Requests |"
echo "| --- | --- | --- | --- |"
requests
for op in create stat read owner append unlink unpack unlink empty unlink; do
    ours=$(${PIN:-} "$work/small" "$op" "$mnt/1/d" "$count")
    sent=$(requests)
    theirs=$(${PIN:-} "$work/small" "$op" "$ref/d" "$count")
    echo "| $op | $ours µs | $theirs µs | $sent |"
done
