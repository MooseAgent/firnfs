#!/usr/bin/env bash
# The two programs of a release, built in containers.
#
#   sudo release/build.sh <directory> [<image of firnfs>]
#
# Leaves firnfs and firnfs-snapshotter in the directory, built from what is
# committed. The toolchains are the images pinned below, run by a containerd
# of this script's own. Dependencies are fetched first, and the builds then
# have no network.
#
# With an image of firnfs, that firnfs holds the build. Its server and its
# snapshotter run from the image as docs/usage.md says, the toolchains are
# unpacked into volumes, the root of every container is a fork, and the
# sources are in volume 1. Every block is checked at the end. Without an
# image, containerd's overlayfs and a directory hold the build. The programs
# are the same byte for byte either way.
#
# Needs containerd with ctr and runc, and docker for the image of firnfs.
set -Eeuo pipefail

# the prefix puts it on the run's page
fail() {
    echo "${GITHUB_ACTIONS:+::error::}$*" >&2
    exit 1
}
trap 'fail "line $LINENO: $BASH_COMMAND"' ERR

out=$(realpath "$1") image=${2:-}
repo=$(dirname "$(dirname "$(realpath "$0")")")
channel=$(sed -n 's/^channel = "\(.*\)"/\1/p' "$repo/rust-toolchain.toml")
golang=$(sed -n 's/^go //p' "$repo/snapshotter/go.mod")
# by digest: a tag can move. not Docker Hub: it limits anonymous pulls
rust_image=mirror.gcr.io/library/rust:$channel-slim@sha256:ad7ede69a91f2774ba938f9beeb7971568f056854f269b7be7b27cfb4d72062e
go_image=mirror.gcr.io/library/golang:$golang-alpine@sha256:3889b425f035be855a72fb4755265311293b6d414521f0a519d819df32222d83

work=$(mktemp -d /var/tmp/firnfs-build.XXXXXX)
name=firnfs-build-$$
top=$work/srv/firn
socket=$work/run/containerd.sock
if [ -n "$image" ]; then
    where=firnfs src=$top/1
else
    where=overlayfs src=$work/src
fi

ctr() { command ctr -a "$socket" -n firnfs "$@"; }
builds=()

cleanup() {
    local status=$? said
    set +e
    trap - ERR
    if [ "$status" != 0 ]; then
        said=$(tail -n 12 "$work/firnfs.log" "$work/snapshotter.log" 2>/dev/null)
        echo "$said"
        said=${said//%/%25}
        [ -z "${GITHUB_ACTIONS:-}" ] || echo "::error::${said//$'\n'/%0A}"
        docker logs "$name" 2>&1 | grep -v '^Error response'
        docker logs "$name-snapshotter" 2>&1 | grep -v '^Error response'
    fi
    if [ -n "${daemon:-}" ]; then
        # a build still going: its ctr removes the container when the task ends
        for task in $(ctr tasks ls -q); do ctr tasks kill -s KILL "$task"; done
        [ ${#builds[@]} = 0 ] || wait "${builds[@]}"
        kill -INT "$daemon"
        wait "$daemon"
    fi
    docker rm -f "$name-snapshotter" "$name" >/dev/null 2>&1
    grep -o " $work[^ ]*" /proc/mounts | sort -r | xargs -r umount -l
    rm -rf --one-file-system "$work"
}
trap cleanup EXIT

# await <container> <test...>: until it holds, while the container runs
await() {
    local container=$1
    shift
    until "$@"; do
        [ "$(docker inspect -f '{{.State.Running}}' "$container")" = true ]
        sleep 0.05
    done
}

mkdir -p "$out" "$work/run"
if [ -z "$image" ]; then
    mkdir "$work/src"
else
    mkdir -p "$work/data" "$work/names" "$top"
    # mounts made below it in a container reach the host
    mount --bind "$work/srv" "$work/srv"
    mount --make-shared "$work/srv"
    docker run --rm -v "$work/data:$work/data" "$image" mkfs "$work/data/img" 8G --sparse
    docker run -d --name "$name" --network none \
        --device /dev/fuse --cap-add SYS_ADMIN --security-opt apparmor=unconfined \
        --security-opt seccomp=unconfined --cap-add SYS_NICE --cap-add SYS_RESOURCE \
        -v "$work/data:$work/data" \
        --mount "type=bind,src=$work/srv,dst=$work/srv,bind-propagation=rshared" \
        "$image" mount "$work/data/img" "$top" >/dev/null
    await "$name" mountpoint -q "$top"
    # the same path here and there: containerd binds what it names
    docker run -d --name "$name-snapshotter" --network none --entrypoint /firnfs-snapshotter \
        -v "$work/run:$work/run" -v "$work/names:$work/names" \
        --mount "type=bind,src=$work/srv,dst=$work/srv,bind-propagation=rslave" \
        "$image" -mount "$top" -root "$work/names" \
        -address "$work/run/snapshotter.sock" -containerd "$socket" >/dev/null
    await "$name-snapshotter" test -S "$work/run/snapshotter.sock"
    plugins="
[proxy_plugins.firnfs]
  type = \"snapshot\"
  address = \"$work/run/snapshotter.sock\"
[proxy_plugins.firnfs-layers]
  type = \"diff\"
  address = \"$work/run/snapshotter.sock\"
[plugins.\"io.containerd.service.v1.diff-service\"]
  default = [\"firnfs-layers\", \"walking\"]
[plugins.\"io.containerd.transfer.v1.local\"]
  [[plugins.\"io.containerd.transfer.v1.local\".unpack_config]]
    platform = \"linux/$(docker version -f '{{.Server.Arch}}')\"
    snapshotter = \"firnfs\"
    differ = \"firnfs-layers\""
fi

cat >"$work/containerd.toml" <<EOF
version = 3
root = "$work/containerd"
state = "$work/state"
[grpc]
  address = "$socket"
${plugins:-}
EOF
containerd -c "$work/containerd.toml" >"$work/containerd.log" 2>&1 &
daemon=$!
until ctr version >/dev/null 2>&1; do
    kill -0 "$daemon" || { tail "$work/containerd.log"; exit 1; }
    sleep 0.1
done

# tools <image> <directory of the sources> [<option of ctr run>...] -- <command...>
tools() {
    local image=$1 at=$2 options=()
    shift 2
    while [ "$1" != -- ]; do options+=("$1"); shift; done
    ctr run --rm --snapshotter "$where" --mount "type=bind,src=$src,dst=/src,options=rbind:rw" \
        --cwd "/src/$at" "${options[@]}" "$image" "$name-$BASHPID-$((step += 1))" "${@:2}"
}
rust() { tools "$rust_image" . --env "RUSTUP_TOOLCHAIN=$channel" --env CARGO_HOME=/src/target/cargo "$@"; }
go() { tools "$go_image" snapshotter --env GOTOOLCHAIN=local --env CGO_ENABLED=0 "$@"; }

# only the fetches have a network
firnfs() {
    ctr images pull "$rust_image"
    rust --net-host -- cargo fetch --locked
    rust -- cargo --offline --locked static
}
snapshotter() {
    ctr images pull "$go_image"
    go --net-host -- go mod vendor
    go -- go build -trimpath -ldflags "-s -w" -o /src/target/release/firnfs-snapshotter .
}

start=$SECONDS step=0
git -C "$repo" archive HEAD | tar -x -C "$src"
firnfs >"$work/firnfs.log" 2>&1 &
builds+=($!)
snapshotter >"$work/snapshotter.log" 2>&1 &
builds+=($!)
# one for each: a build that fails does not wait for the other
wait -n
wait -n
install -t "$out" "$src/target/release/firnfs" "$src/target/release/firnfs-snapshotter"
took=$((SECONDS - start))

if [ -n "$image" ]; then
    kill -INT "$daemon"
    wait "$daemon" || true
    daemon=
    docker rm -f "$name-snapshotter" >/dev/null
    docker stop "$name" >/dev/null
    docker run --rm -v "$work/data:$work/data" "$image" check "$work/data/img"
fi
echo "${GITHUB_ACTIONS:+::notice::}built in $took s on $where: $(cd "$out" && stat -c '%n %s bytes' firnfs firnfs-snapshotter | paste -sd, | sed 's/,/, /')"
