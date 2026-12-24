#!/usr/bin/env bash
# The container image, building firnfs on firnfs.
#
#   sudo suites/image.sh <firnfs binary, from `cargo static`>
#
# Makes the image from the binary and runs the server as docs/usage.md says.
# The checkout and its dependencies go to a volume that is then sealed. A
# container builds firnfs in a fork of it, without network, and another
# builds it in a copy on the host's filesystem. Fails unless the two results
# are the same byte for byte. The server then becomes the program that was
# built on it, without unmounting, and checks every block.
#
# Needs docker, and cargo for the dependencies.
. "$(dirname "$0")/rig.sh"

firnfs=$(realpath "$1")
repo=$(dirname "$here")
channel=$(sed -n 's/^channel = "\(.*\)"/\1/p' "$repo/rust-toolchain.toml")
tools=rust:$channel-slim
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
    docker volume rm "$name" >/dev/null 2>&1
    docker image rm "$name" >/dev/null 2>&1
    let_go "$top"
    umount "$work/srv" 2>/dev/null
    rm -f "$work/data/img" "$work/log" "$work/context/target/release/firnfs"
    rmdir "$work/context/target/release" "$work/context/target" "$work/context" \
        "$work/data" "$top" "$work/srv" "$work"
}
trap cleanup EXIT

mkdir -p "$work/context/target/release" "$work/data" "$top"
cp "$firnfs" "$work/context/target/release/firnfs"
docker build -q -t "$name" -f "$repo/Dockerfile" "$work/context" >/dev/null
# 125 and up: the runtime could not start it
started=0
docker run --rm "$name" >/dev/null 2>&1 || started=$?
[ "$started" -lt 125 ] || fail "$1 does not run in an empty image: build it with cargo static"

# mounts made below it in a container reach the host
mount --bind "$work/srv" "$work/srv"
mount --make-shared "$work/srv"

# serve <privileges...>: as docs/usage.md has it
serve() {
    docker run -d --name "$name" --network none --device /dev/fuse "$@" \
        -v "$work/data:/data" --mount "type=bind,src=$work/srv,dst=/srv,bind-propagation=rshared" \
        "$name" mount /data/img /srv/firn >/dev/null
    until mountpoint -q "$top"; do
        [ "$(docker inspect -f '{{.State.Running}}' "$name")" = true ] || exit 1
        sleep 0.05
    done
}
inside() { docker exec "$name" /firnfs "$@"; }
# what a step that failed had to say
said() {
    cat "$work/log" >&2
    exit 1
}

docker run --rm -v "$work/data:/data" "$name" mkfs /data/img 4G --sparse

# the least it takes. the profiles of the runtime forbid io_uring
serve --cap-add SYS_ADMIN --security-opt apparmor=unconfined
echo served >"$top/1/least"
[ "$(cat "$top/1/least")" = served ]
rm "$top/1/least"
docker stop "$name" >/dev/null
! mountpoint -q "$top" || fail "stopped, and still mounted"
docker rm "$name" >/dev/null

serve --cap-add SYS_ADMIN --cap-add SYS_NICE --cap-add SYS_RESOURCE \
    --security-opt apparmor=unconfined --security-opt seccomp=unconfined

# what is committed, and where cargo then finds what it depends on
git -C "$repo" archive HEAD | tar -x -C "$top/1"
(cd "$top/1" && cargo vendor --locked vendor 2>"$work/log" >>.cargo/config.toml) || said
sync -f "$top/1"
inside seal /srv/firn 1
fork=$top/$(inside fork /srv/firn 1)

docker pull -q "$tools" >/dev/null
# tools <options...> -- <command...>: without network, on this toolchain
tools() {
    local options=()
    while [ "$1" != -- ]; do options+=("$1"); shift; done
    docker run --rm --network none -e "RUSTUP_TOOLCHAIN=$channel" "${options[@]}" "$tools" "${@:2}"
}
# build <what is /src>: seconds it took
build() {
    local start=$SECONDS
    tools -v "$1:/src" -w /src -- cargo --offline --locked static >"$work/log" 2>&1 || said
    echo $((SECONDS - start))
}

docker volume create "$name" >/dev/null
tools -v "$top/1:/sealed:ro" -v "$name:/src" -- cp -a /sealed/. /src
on_firnfs=$(build "$fork")
beside=$(build "$name")
built=$fork/target/release/firnfs
size=$(stat -c %s "$built")
tools -v "$name:/beside:ro" -v "$fork:/src:ro" -- cmp /beside/target/release/firnfs /src/target/release/firnfs ||
    fail "built on firnfs and beside it, the two programs differ"

# the server becomes what was built on it
docker cp -q "$built" "$name:/firnfs"
inside upgrade /srv/firn
cmp "/proc/$(docker inspect -f '{{.State.Pid}}' "$name")/exe" "$built"
inside check /srv/firn
docker stop "$name" >/dev/null
docker run --rm -v "$work/data:/data" "$name" check /data/img

echo "${GITHUB_ACTIONS:+::notice::}built in $on_firnfs s on firnfs and in $beside s beside it: the same $size bytes"
