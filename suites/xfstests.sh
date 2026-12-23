#!/usr/bin/env bash
# xfstests: what Linux's own filesystems are tested with.
#
#   sudo suites/xfstests.sh <firnfs binary> [arguments of check, or -g quick]
#
# Fails if a test fails that xfstests.known does not list. Adds the users the
# tests want and links /sbin/mount.fuse.firnfs: for a machine to throw away.
# Results stay in the cache.
. "$(dirname "$0")/rig.sh"

firnfs=$(realpath "$1")
shift
suite=$(fstests)
for user in fsgqa fsgqa2 123456-fsgqa; do
    id "$user" >/dev/null 2>&1 || useradd --badname -m "$user"
done
ln -sfn "$firnfs" /sbin/mount.fuse.firnfs

work=$(mktemp -d "${SUITE_DIR:-/var/tmp}/firnfs-suite.XXXXXX")
# some tests run as a user of their own
chmod 755 "$work"
mkdir "$work/test" "$work/scratch"
devices=()
unrig() {
    set +e
    cd /
    let_go "$work/test"
    let_go "$work/scratch"
    losetup -d "${devices[@]}"
    rm -f "$work"/*.img "$work/config" "$work/format" "$work/log"
    rmdir "$work/test" "$work/scratch" "$work"
}
trap unrig EXIT

# a test may ask for a size, or have left another filesystem there
cat >"$work/format" <<FORMAT
#!/bin/sh
truncate -s "\${2:-6G}" "\$(losetup -n -O BACK-FILE "\$1")"
losetup -c "\$1"
exec "$firnfs" mkfs "\$1" --force
FORMAT
chmod +x "$work/format"
for name in test scratch; do
    truncate -s 6G "$work/$name.img"
    devices+=("$(losetup --show -f "$work/$name.img")")
    "$work/format" "${devices[-1]}"
done

export HOST_OPTIONS=$work/config
cat >"$HOST_OPTIONS" <<CONFIG
export FSTYP=fuse FUSE_SUBTYP=.firnfs
export TEST_DEV=${devices[0]} TEST_DIR=$work/test
export SCRATCH_DEV=${devices[1]} SCRATCH_MNT=$work/scratch
export RESULT_BASE=$cache/results
export FIRNFS=$firnfs FIRNFS_FORMAT=$work/format
CONFIG
cd "$suite"
# these mount one device at several places, and each try waits 10 s for the
# server that has it to leave
twice=generic/409,generic/410,generic/411,generic/732
[ $# -gt 0 ] || set -- -g quick -e "$twice"
# some tests end in a signal on purpose, and a core file is a failure
ulimit -c 0
# CI ignores SIGPIPE, and tests count on it
env --default-signal=PIPE ./check "$@" >"$work/log" 2>&1 || true
awk '/output mismatch|\[failed|^_check|damaged/ { shown = 12 } shown-- > 0' "$work/log"
# what the kernel had to say, where a test failed for that
for said in $(sed -n 's/^Failures: //p' "$work/log"); do
    said=$cache/results/$said.dmesg
    [ -f "$said" ] && { echo "$said:"; grep -m1 -A25 -E 'WARNING:|BUG:|Oops|INFO:' "$said" || tail -5 "$said"; }
done
grep -E '^(Failed|Passed)' "$work/log"
count() { sed -n "s/^$1: //p" "$work/log" | wc -w; }
echo "$(($(count Ran) - $(count 'Not run'))) apply here"
sed -n 's/^Failures: //p' "$work/log" | tr ' ' '\n' | awk NF | judge "$here/xfstests.known"
