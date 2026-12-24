# the binary is static and comes from outside: the bytes that were tested
FROM scratch
COPY target/release/firnfs /firnfs
ENTRYPOINT ["/firnfs"]
