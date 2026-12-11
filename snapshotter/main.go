package main

import (
	"flag"
	"fmt"
	"io"
	"net"
	"os"

	snapshotsapi "github.com/containerd/containerd/api/services/snapshots/v1"
	"github.com/containerd/containerd/v2/contrib/snapshotservice"
	"google.golang.org/grpc"
)

// service is the snapshotter, listening on a socket.
type service struct {
	server      *grpc.Server
	listener    net.Listener
	snapshotter io.Closer
}

func listen(address, root, mountpoint string) (*service, error) {
	sn, err := newSnapshotter(root, mountpoint)
	if err != nil {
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
	return &service{server, listener, sn}, nil
}

func (s *service) Serve() error {
	return s.server.Serve(s.listener)
}

func (s *service) Close() error {
	s.server.Stop()
	return s.snapshotter.Close()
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
	service, err := listen(*address, *root, *mountpoint)
	if err == nil {
		err = service.Serve()
	}
	if err != nil {
		fmt.Fprintln(os.Stderr, err)
		os.Exit(1)
	}
}
