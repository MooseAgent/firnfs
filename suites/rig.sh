# Sourced by the suites: a filesystem to run them on.
#
#   rig <firnfs binary> <size> [device]
#
# On an image file, or on a loop device over one.
# Sets work (scratch, emptied on exit), top (mountpoint) and vol (volume 1).
# SUITE_DIR: where scratch goes. SUITE_CACHE: where what is built stays.
set -Eeuo pipefail

# the prefix puts it on the run's page
fail() {
    echo "${GITHUB_ACTIONS:+::error::}$*" >&2
    exit 1
}
trap 'fail "line $LINENO: $BASH_COMMAND"' ERR

cache=${SUITE_CACHE:-$HOME/.cache/firnfs-suites}
here=$(dirname "$(realpath "${BASH_SOURCE[0]}")")

rig() {
    firnfs=$(realpath "$1")
    work=$(mktemp -d "${SUITE_DIR:-/var/tmp}/firnfs-suite.XXXXXX")
    top=$work/top vol=$work/top/1
    # databases run as a user of their own
    chmod 755 "$work"
    mkdir "$top"
    trap unrig EXIT
    disk=$work/img
    if [ "${3:-}" = device ]; then
        truncate -s "$2" "$disk"
        disk=$(losetup --show -f "$disk")
        "$firnfs" mkfs "$disk"
    else
        "$firnfs" mkfs "$disk" "$2" --sparse
    fi
    serve
}

serve() {
    "$firnfs" mount "$disk" "$top" 2>>"$work/server" &
    server=$!
    until mountpoint -q "$top"; do
        kill -0 "$server" || { cat "$work/server"; exit 1; }
        sleep 0.05
    done
}

# as a power cut does to the server, not to the host's page cache
kill_server() {
    kill -9 "$server"
    wait "$server" 2>/dev/null || true
    umount -l "$top"
}

unmount() {
    umount "$top"
    wait "$server"
}

# whatever still holds it
let_go() {
    mountpoint -q "$1" || return 0
    for _ in $(seq 50); do
        umount "$1" 2>/dev/null && return
        sleep 0.1
    done
    umount -l "$1"
}

unrig() {
    local status=$?
    set +e
    trap - ERR
    cd /
    let_go "$top"
    wait
    [ "$status" = 0 ] || cat "$work/server"
    [ "$disk" = "$work/img" ] || losetup -d "$disk"
    rm -f "$work"/*.log "$work/server" "$work/img" "$work"/run/.s.*
    rmdir "$top" "$work"/run "$work" 2>/dev/null
}

# pinned <name> <repository> <commit>: a checkout in the cache
pinned() {
    local dir=$cache/$1
    if [ "$(git -C "$dir" rev-parse HEAD 2>/dev/null)" != "$3" ]; then
        git init -q "$dir"
        git -C "$dir" fetch -q --depth 1 "$2" "$3"
        git -C "$dir" checkout -q --force FETCH_HEAD
    fi
    echo "$dir"
}

# fstests: the built xfstests. fsx and fsstress are in its ltp/
fstests() {
    local dir
    dir=$(pinned xfstests https://github.com/kdave/xfstests 71641219a506ac62bfa231592394265ca812670e)
    git -C "$dir" checkout -q -- common/rc
    git -C "$dir" apply "$here/xfstests.patch"
    if [ ! -x "$dir/ltp/fsx" ]; then
        make -s -C "$dir" -j"$(nproc)" >"$cache/xfstests.log" 2>&1 ||
            { tail "$cache/xfstests.log" >&2; return 1; }
    fi
    echo "$dir"
}

# judge <list of known failures>: what failed, one per line on stdin.
# a known one that passes is only named: some depend on the kernel
judge() {
    local failed known new
    failed=$(sort -u)
    known=$(sed 's/#.*//' "$1" | awk 'NF { print $1 }' | sort -u)
    new=$(comm -23 <(echo "$failed") <(echo "$known") | awk 'NF')
    echo "known to fail and did not: $(comm -13 <(echo "$failed") <(echo "$known") | xargs)"
    [ -z "$new" ] || fail "failed: ${new//$'\n'/ }"
    echo "failed: only what is known to"
}
