# both are static and come from outside: the bytes that were tested
FROM scratch
# the package on GitHub belongs to the repository
LABEL org.opencontainers.image.source=https://github.com/firnfs/firnfs
COPY --chmod=755 firnfs firnfs-snapshotter /
ENTRYPOINT ["/firnfs"]
