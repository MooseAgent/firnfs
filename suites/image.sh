#!/usr/bin/env bash
# The container image, run as docs/usage.md says.
#
#   sudo suites/image.sh <firnfs binary, with firnfs-snapshotter beside it>
#
# Makes the image from the two programs. Serves a filesystem with the least
# privileges and with all of them, gives a fork to another container, kills
# the server and starts it again where its mount was left, puts a new copy
# of the program in its place without unmounting, and checks every block.
# release/build.sh runs the snapshotter from the image.
#
# Needs docker.
. "$(dirname "$0")/rig.sh"

programs=$(dirname "$(realpath "$1")")
repo=$(dirname "$here")
# as snapshotter/host_test.go has it
alpine=mirror.gcr.io/library/alpine:3.21@sha256:bc21487101ae47172509130ee1092cc273a831968d64b617776d1f69c81e42ab
work=$(mktemp -d "${SUITE_DIR:-/var/tmp}/firnfs-suite.XXXXXX")
name=firnfs-suite-$$
# the parent: a mount point with a dead mount on it cannot be bound
top=$work/srv/firn

cleanup() {
    local status=$?
    set +e
    trap - ERR
    [ "$status" = 0 ] || docker logs "$name" 2>&1 | grep -v '^Error response'
    docker rm -f "$name" >/dev/null 2>&1
    docker image rm "$name" >/dev/null 2>&1
    let_go "$top"
    umount "$work/srv" 2>/dev/null
    rm -f "$work/data/img"
    rmdir "$work/data" "$top" "$work/srv" "$work"
}
trap cleanup EXIT

mkdir -p "$work/data" "$top"
docker build -q -t "$name" -f "$repo/release/Dockerfile" "$programs" >/dev/null
docker run --rm "$name" version >/dev/null ||
    fail "$1 does not run in an empty image: build it with cargo static"
docker run --rm --entrypoint /firnfs-snapshotter "$name" -h 2>/dev/null ||
    fail "the snapshotter beside $1 does not run in an empty image: build it with CGO_ENABLED=0"

# mounts made below it in a container reach the host
mount --bind "$work/srv" "$work/srv"
mount --make-shared "$work/srv"

# await <command...>: until it succeeds, while the server runs
await() {
    until "$@" 2>/dev/null; do
        [ "$(docker inspect -f '{{.State.Running}}' "$name")" = true ]
        sleep 0.05
    done
}
# serve <privileges...>: as docs/usage.md has it
serve() {
    docker run -d --name "$name" --network none --device /dev/fuse "$@" \
        -v "$work/data:/data" --mount "type=bind,src=$work/srv,dst=/srv,bind-propagation=rshared" \
        "$name" mount /data/img /srv/firn >/dev/null
    await mountpoint -q "$top"
}
inside() { docker exec "$name" /firnfs "$@"; }

docker run --rm -v "$work/data:/data" "$name" mkfs /data/img 1G --sparse

# the least it takes. the profiles of the runtime forbid io_uring
serve --cap-add SYS_ADMIN --security-opt apparmor=unconfined
echo served >"$top/1/least"
[ "$(cat "$top/1/least")" = served ]
docker stop "$name" >/dev/null
! mountpoint -q "$top" || fail "stopped, and still mounted"
docker rm "$name" >/dev/null

serve --cap-add SYS_ADMIN --cap-add SYS_NICE --cap-add SYS_RESOURCE \
    --security-opt apparmor=unconfined --security-opt seccomp=unconfined
[ "$(cat "$top/1/least")" = served ]

# a volume is a directory to another container
inside seal /srv/firn 1
fork=$top/$(inside fork /srv/firn 1)
docker run -q --rm --network none -v "$fork:/work" "$alpine" sh -c 'cat /work/least >/work/made'
sync "$fork/made"
[ "$(cat "$fork/made")" = served ]
[ ! -e "$top/1/made" ]

# killed, its mount stays and answers nothing. the next server takes the place
docker kill "$name" >/dev/null
docker start "$name" >/dev/null
await test -e "$fork/made"
[ "$(cat "$fork/made")" = served ]

# a new file at the path the server was started from, then the server is it
server=/proc/$(docker inspect -f '{{.State.Pid}}' "$name")/exe
docker cp -q "$programs/firnfs" "$name:/firnfs"
[ "$(readlink "$server")" = "/firnfs (deleted)" ]
inside upgrade /srv/firn
[ "$(readlink "$server")" = /firnfs ]
[ "$(cat "$fork/made")" = served ]

inside check /srv/firn
docker stop "$name" >/dev/null
docker run --rm -v "$work/data:/data" "$name" check /data/img
