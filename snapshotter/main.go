package main

import (
	"flag"
	"fmt"
	"io"
	"net"
	"os"
	"path/filepath"

	diffapi "github.com/containerd/containerd/api/services/diff/v1"
	snapshotsapi "github.com/containerd/containerd/api/services/snapshots/v1"
	"github.com/containerd/containerd/v2/contrib/diffservice"
	"github.com/containerd/containerd/v2/contrib/snapshotservice"
	"google.golang.org/grpc"
)

type service struct {
	server      *grpc.Server
	listener    net.Listener
	snapshotter io.Closer
	layers      io.Closer
}

// one socket serves both plugins
func listen(address, root, mountpoint, containerd string) (*service, error) {
	sn, err := newSnapshotter(root, mountpoint)
	if err != nil {
		return nil, err
	}
	if err := os.MkdirAll(filepath.Dir(address), 0755); err != nil {
		sn.Close()
		return nil, err
	}
	if err := os.RemoveAll(address); err != nil {
		sn.Close()
		return nil, err
	}
	listener, err := net.Listen("unix", address)
	if err != nil {
		sn.Close()
		return nil, err
	}
	server := grpc.NewServer()
	snapshotsapi.RegisterSnapshotsServer(server, snapshotservice.FromSnapshotter(sn))
	applier := &layers{vols: volumes{mountpoint}, address: containerd}
	diffapi.RegisterDiffServer(server, diffservice.FromApplierAndComparer(applier, nil))
	return &service{server, listener, sn, applier}, nil
}

func (s *service) Serve() error {
	return s.server.Serve(s.listener)
}

func (s *service) Close() error {
	s.server.Stop()
	s.layers.Close()
	return s.snapshotter.Close()
}

func main() {
	address := flag.String("address", "/run/firnfs/snapshotter.sock", "socket containerd reaches this snapshotter on")
	root := flag.String("root", "/var/lib/firnfs-snapshotter", "directory for the names of snapshots")
	mountpoint := flag.String("mount", "", "where the firnfs that holds the snapshots is mounted")
	containerd := flag.String("containerd", "/run/containerd/containerd.sock", "containerd's socket, to read the layers it asks this plugin to apply")
	flag.Parse()
	if *mountpoint == "" {
		flag.Usage()
		os.Exit(2)
	}
	service, err := listen(*address, *root, *mountpoint, *containerd)
	if err == nil {
		err = service.Serve()
	}
	if err != nil {
		fmt.Fprintln(os.Stderr, err)
		os.Exit(1)
	}
}
