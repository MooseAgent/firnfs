package main

import (
	"flag"
	"fmt"
	"net"
	"os"

	snapshotsapi "github.com/containerd/containerd/api/services/snapshots/v1"
	"github.com/containerd/containerd/v2/contrib/snapshotservice"
	"google.golang.org/grpc"
)

func serve(address, root, mountpoint string) error {
	sn, err := newSnapshotter(root, mountpoint)
	if err != nil {
		return err
	}
	defer sn.Close()
	if err := os.RemoveAll(address); err != nil {
		return err
	}
	listener, err := net.Listen("unix", address)
	if err != nil {
		return err
	}
	server := grpc.NewServer()
	snapshotsapi.RegisterSnapshotsServer(server, snapshotservice.FromSnapshotter(sn))
	return server.Serve(listener)
}

func main() {
	address := flag.String("address", "/run/firnfs-snapshotter.sock", "socket containerd reaches this snapshotter on")
	root := flag.String("root", "/var/lib/firnfs-snapshotter", "directory for the names of snapshots")
	mountpoint := flag.String("mount", "", "where the firnfs that holds the snapshots is mounted")
	flag.Parse()
	if *mountpoint == "" {
		flag.Usage()
		os.Exit(2)
	}
	if err := serve(*address, *root, *mountpoint); err != nil {
		fmt.Fprintln(os.Stderr, err)
		os.Exit(1)
	}
}
