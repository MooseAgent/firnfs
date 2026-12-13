// one small-file operation, COUNT times, microseconds each.
//   small <operation> <directory> <count>
#define _GNU_SOURCE
#include <fcntl.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/stat.h>
#include <time.h>
#include <unistd.h>

static char block[4096];
static const struct timespec stamps[2] = {{1700000000, 0}, {1700000000, 0}};

static int fail(const char *what) {
    perror(what);
    exit(1);
}

static void made(const char *path, int data, int owned) {
    int fd = open(path, O_CREAT | O_WRONLY | O_EXCL, 0644);
    if (fd < 0) fail(path);
    if (data && write(fd, block, sizeof block) != sizeof block) fail("write");
    if (owned && (fchown(fd, 1000, 1000) || fchmod(fd, 0755))) fail("fchown");
    close(fd);
    if (owned && utimensat(AT_FDCWD, path, stamps, 0)) fail("utimensat");
}

static void one(const char *op, const char *path) {
    struct stat st;
    int fd;
    if (!strcmp(op, "empty")) made(path, 0, 0);
    else if (!strcmp(op, "create")) made(path, 1, 0);
    else if (!strcmp(op, "unpack")) made(path, 1, 1);
    else if (!strcmp(op, "stat")) { if (stat(path, &st)) fail(path); }
    else if (!strcmp(op, "unlink")) { if (unlink(path)) fail(path); }
    else if (!strcmp(op, "owner")) {
        if (chown(path, 1000, 1000) || chmod(path, 0755) || utimensat(AT_FDCWD, path, stamps, 0)) fail(path);
    } else if (!strcmp(op, "read")) {
        if ((fd = open(path, O_RDONLY)) < 0 || read(fd, block, sizeof block) < 0) fail(path);
        close(fd);
    } else if (!strcmp(op, "append")) {
        if ((fd = open(path, O_WRONLY | O_APPEND)) < 0 || write(fd, block, 512) != 512) fail(path);
        close(fd);
    } else {
        fprintf(stderr, "unknown operation %s\n", op);
        exit(2);
    }
}

int main(int argc, char **argv) {
    if (argc != 4) return 2;
    int count = atoi(argv[3]);
    char path[4096];
    struct timespec a, b;
    clock_gettime(CLOCK_MONOTONIC, &a);
    for (int i = 0; i < count; i++) {
        snprintf(path, sizeof path, "%s/f%07d", argv[2], i);
        one(argv[1], path);
    }
    clock_gettime(CLOCK_MONOTONIC, &b);
    printf("%.1f\n", ((b.tv_sec - a.tv_sec) * 1e9 + (b.tv_nsec - a.tv_nsec)) / 1e3 / count);
    return 0;
}
