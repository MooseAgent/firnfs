# Releases

A release is two static programs for x86-64 and arm64, `firnfs` and its containerd snapshotter, as files and as one container image. CI makes it when a commit on `main` passes and carries a version that has no tag yet. The programs are built on firnfs.

## What a release holds

This table lists the files of a release on GitHub.

| File | What it is |
| --- | --- |
| `firnfs-linux-amd64`, `firnfs-linux-arm64` | The program |
| `firnfs-snapshotter-linux-amd64`, `firnfs-snapshotter-linux-arm64` | The containerd snapshotter |
| `image` | One line that names the container image by digest, as `ghcr.io/firnfs/firnfs@sha256:<digest>` |

The image holds `/firnfs` and `/firnfs-snapshotter` for both architectures and nothing else. The registry also has it as `:<version>` and `:latest`, and each architecture alone as `:<version>-amd64` and `:<version>-arm64`. Whoever may push can move a registry tag. The line in `image` can name one image only, and it is a file of the release.

## How the programs are built

`release/build.sh` builds both programs from a commit. The toolchains are two images pinned by digest, the official `rust` and `golang` ones, run by a containerd that the script starts for itself. Dependencies are fetched first and checked against `Cargo.lock` and `go.sum`. The compilers then run without network.

Given an image of firnfs, the script puts the build on that firnfs. The server and the snapshotter run from the image as [usage.md](usage.md#containerd) says. containerd unpacks the two toolchains into volumes, the root of every build container is a fork, and the sources, the dependencies and the build directory are in volume 1. At the end `firnfs check` reads every block. Without an image, the same build runs on containerd's overlayfs and a directory.

CI runs the script three times for each architecture, on three machines.

1. `build` runs it on a firnfs that the last release serves. It finds that release's image through its `image` file. Every suite and workload of the run then uses the programs this job made, and they are the ones that ship.
2. `rebuild (on firnfs)` runs it on a firnfs served by the programs from step 1.
3. `rebuild (on overlayfs)` runs it on no firnfs.

The three results have to be the same byte for byte. Step 2 says that the firnfs about to ship carries a build of itself. Step 3 says that the filesystem under the build did not change what came out, which a release that altered files it served would not pass.

Before the first release there is no image to start from, and `build` makes one on its runner from the same commit. A run started by hand can ask for that as well, for the case that a release cannot serve the build of its successor.

## What each job may write

Every job that compiles or tests has read access to the repository and nothing else: no secret, and no cache of a file that ships. These jobs run code from elsewhere, namely build scripts of dependencies, toolchain images, test suites and the last release.

Two jobs can write, and they run after all others passed, only for `main` of `firnfs/firnfs`. They use no action, only `gh` and `docker` as the runner has them, and they treat the programs as files. Neither starts one.

| Job | May write | What it does |
| --- | --- | --- |
| `publish` | Packages | Puts the programs into the image and pushes it |
| `release` | Repository contents | Makes a draft release at the run's commit, attaches the programs and the image's digest, and publishes the draft as its last step |

Both take the programs from the run's artifacts and compare them with digests that `build` reported as job outputs. Any job of a run can replace an artifact. Only the job itself sets its outputs.

A dependency or a toolchain image that is compromised changes all three builds alike, so the result is a release with a bad program. It cannot change the repository, move a tag or touch an earlier release, because the job it runs in cannot write.

## Making a release

Raise `version` in `Cargo.toml`. When CI passes for that commit on `main` and there is no tag `v<version>`, the run releases it. Runs of `main` go one after another, so two runs cannot release one version.

A published release is final. With immutable releases on, GitHub locks the tag and the files and signs an attestation of both, which `gh release verify` and `gh release verify-asset` check, by GitHub's documentation. A tag name that a release used cannot be used again, so a mistake is fixed by the next version. A run that fails before the last step leaves at most a draft, and the next attempt removes it.

Two settings are outside the workflow. Immutable releases are turned on in the repository's settings, under Releases, and apply to releases made afterwards. A new package on `ghcr.io` is private, and the image has to be made public once: the `build` job of the next commit pulls it without a token.
