package main

import (
	"fmt"
	"os"
	"path/filepath"
	"strconv"
	"unsafe"

	"golang.org/x/sys/unix"
)

// ioctls on top directory. numbers from crates/firnfs/src/control.rs
const (
	ioWrite = 1
	ioRead  = 2

	forkRequest  = (ioRead|ioWrite)<<30 | 16<<16 | 0xfe<<8 | 1
	sealRequest  = ioWrite<<30 | 8<<16 | 0xfe<<8 | 2
	dropRequest  = ioWrite<<30 | 8<<16 | 0xfe<<8 | 3
	usageRequest = (ioRead|ioWrite)<<30 | 16<<16 | 0xfe<<8 | 5
)

// sealed and empty for good
const scratch = 0

type volumes struct {
	mount string
}

func (v volumes) path(vol uint64) string {
	return filepath.Join(v.mount, strconv.FormatUint(vol, 10))
}

func (v volumes) send(request uintptr, arg *[2]uint64) error {
	top, err := os.Open(v.mount)
	if err != nil {
		return err
	}
	defer top.Close()
	_, _, errno := unix.Syscall(unix.SYS_IOCTL, top.Fd(), request, uintptr(unsafe.Pointer(arg)))
	if errno != 0 {
		return errno
	}
	return nil
}

// `from` must be sealed
func (v volumes) fork(from, to uint64) error {
	if err := v.send(forkRequest, &[2]uint64{from, to}); err != nil {
		return fmt.Errorf("fork volume %d as %d: %w", from, to, err)
	}
	return nil
}

func (v volumes) seal(vol uint64) error {
	if err := v.send(sealRequest, &[2]uint64{vol}); err != nil {
		return fmt.Errorf("seal volume %d: %w", vol, err)
	}
	return nil
}

func (v volumes) drop(vol uint64) error {
	if err := v.send(dropRequest, &[2]uint64{vol}); err != nil {
		return fmt.Errorf("drop volume %d: %w", vol, err)
	}
	return nil
}

// changed since fork: nodes, bytes
func (v volumes) usage(vol uint64) (nodes, bytes uint64, err error) {
	arg := [2]uint64{vol}
	if err := v.send(usageRequest, &arg); err != nil {
		return 0, 0, fmt.Errorf("usage of volume %d: %w", vol, err)
	}
	return arg[0], arg[1], nil
}
