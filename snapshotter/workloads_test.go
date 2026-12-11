//go:build containers

// What containers cost on firnfs, beside overlayfs under the same
// containerd on the same disk. Prints a table and checks only that the
// work gets done: the numbers are for reading, not for passing.
//
//	go test -tags containers -run Workloads .
package main

import (
	"cmp"
	"fmt"
	"os"
	"os/exec"
	"slices"
	"strconv"
	"strings"
	"sync"
	"testing"
	"time"

	containerd "github.com/containerd/containerd/v2/client"
)

// table is what each workload measured on each snapshotter.
type table struct {
	rows  []string
	cells map[string]map[string]string
}

func (r *table) put(row, column, cell string) {
	if r.cells == nil {
		r.cells = map[string]map[string]string{}
	}
	if r.cells[row] == nil {
		r.rows = append(r.rows, row)
		r.cells[row] = map[string]string{}
	}
	r.cells[row][column] = cell
}

func (r *table) markdown(columns ...string) string {
	var text strings.Builder
	fmt.Fprintf(&text, "| Workload | %s |\n| --- |%s\n", strings.Join(columns, " | "), strings.Repeat(" --- |", len(columns)))
	for _, row := range r.rows {
		fmt.Fprintf(&text, "| %s |", row)
		for _, column := range columns {
			fmt.Fprintf(&text, " %s |", r.cells[row][column])
		}
		text.WriteString("\n")
	}
	return text.String()
}

func seconds(d time.Duration) string {
	return fmt.Sprintf("%.2f s", d.Seconds())
}

func timed(work func()) time.Duration {
	start := time.Now()
	work()
	return time.Since(start)
}

// millis runs a script that prints how long its work took, measured
// inside the container so that starting the script is not counted.
func millis(b *box, uid uint32, work string) time.Duration {
	b.t.Helper()
	out := b.must(uid, "s=$(date +%s%N)\n"+work+"\necho $(( ($(date +%s%N) - s) / 1000000 ))")
	fields := strings.Fields(out)
	ms, err := strconv.Atoi(fields[len(fields)-1])
	if err != nil {
		b.t.Fatalf("%s: no time in %q", b.id, out)
	}
	return time.Duration(ms) * time.Millisecond
}

// cpu is the processor time the firnfs server has used.
func (h *host) cpu(t *testing.T) time.Duration {
	t.Helper()
	stat, err := os.ReadFile(fmt.Sprintf("/proc/%d/stat", h.server.Pid))
	if err != nil {
		t.Fatal(err)
	}
	// Fields 14 and 15, counted after the command's closing bracket.
	fields := strings.Fields(string(stat[strings.LastIndexByte(string(stat), ')')+1:]))
	user, _ := strconv.Atoi(fields[11])
	system, _ := strconv.Atoi(fields[12])
	return time.Duration(user+system) * time.Second / 100
}

// served is how many requests of each kind the firnfs server has
// answered, and the milliseconds it spent in them.
type served map[string][2]float64

func (h *host) served(t *testing.T) served {
	t.Helper()
	out, err := exec.Command(firnfs(), "stats", h.mount).Output()
	if err != nil {
		t.Fatal(err)
	}
	kinds := served{}
	for _, line := range strings.Split(string(out), "\n")[1:] {
		if fields := strings.Fields(line); len(fields) == 4 {
			count, _ := strconv.ParseFloat(fields[1], 64)
			total, _ := strconv.ParseFloat(fields[2], 64)
			kinds[fields[0]] = [2]float64{count, total}
		}
	}
	return kinds
}

// since lists the requests answered after `before`, most frequent first.
func (now served) since(before served) string {
	var names []string
	for name, kind := range now {
		if kind[0] > before[name][0] {
			names = append(names, name)
		}
	}
	slices.SortFunc(names, func(a, b string) int {
		return cmp.Compare(now[b][0]-before[b][0], now[a][0]-before[a][0])
	})
	var text []string
	for _, name := range names {
		count, total := now[name][0]-before[name][0], now[name][1]-before[name][1]
		text = append(text, fmt.Sprintf("%s %.0f (%.0f ms)", name, count, total))
	}
	return strings.Join(text, ", ")
}

const imports = `python3 -c "import asyncio, decimal, email, http.server, json, sqlite3, ssl"`

// tps is the rate pgbench reports.
func tps(t *testing.T, out string) string {
	t.Helper()
	for _, line := range strings.Split(out, "\n") {
		if rate, found := strings.CutPrefix(line, "tps = "); found {
			return strings.Fields(rate)[0][:strings.IndexByte(rate, '.')] + " /s"
		}
	}
	t.Fatalf("no rate in:\n%s", out)
	return ""
}

func TestWorkloads(t *testing.T) {
	// Every block of the image is written once before the mount, as on a
	// disk in use: on a sparse file each first write to a block would
	// cost what the file system underneath charges to place it.
	h := newHost(t, "8G")
	interpreter, database := h.fetch(t, python), h.fetch(t, postgres)
	var results table
	var requests strings.Builder

	for _, sn := range []string{firn, overlay} {
		t.Run(sn, func(t *testing.T) {
			cpu, answered := h.cpu(t), h.served(t)
			put := func(row string, cell string) {
				results.put(row, sn, cell)
				if sn == firn {
					now, served := h.cpu(t), h.served(t)
					results.put(row, "server CPU", seconds(now-cpu))
					fmt.Fprintf(&requests, "- %s: %s\n", row, served.since(answered))
					cpu, answered = now, served
				}
			}
			unpack := func(row string, image containerd.Image) {
				took := timed(func() {
					if err := image.Unpack(h.ctx, sn); err != nil {
						t.Fatal(err)
					}
				})
				put(row, seconds(took))
			}
			unpack("Unpack python:3.13-slim", interpreter)
			unpack("Unpack postgres:17", database)

			const churn = 20
			took := timed(func() {
				for i := range churn {
					t.Run("churn", func(t *testing.T) {
						h.startOn(t, on{sn, interpreter, ""}, fmt.Sprintf("%s-churn-%d", sn, i), idle)
					})
				}
			})
			put("Create, start and remove a container", fmt.Sprintf("%d ms", took.Milliseconds()/churn))

			b := h.startOn(t, on{sn, interpreter, ""}, sn+"-python", idle)
			put("Python with seven imports, first run", fmt.Sprintf("%d ms", millis(b, 0, imports).Milliseconds()))
			took = millis(b, 0, "for i in $(seq 20); do "+imports+"; done")
			put("The same, cached", fmt.Sprintf("%d ms", took.Milliseconds()/20))
			put("Copy the standard library (`cp -a`, `sync`)", seconds(millis(b, 0, "cp -a /usr/local/lib/python3.13 /copy; sync")))
			put("`find / -xdev`, first run", seconds(millis(b, 0, "find / -xdev > /dev/null")))
			put("`find / -xdev`, cached", seconds(millis(b, 0, "find / -xdev > /dev/null")))
			put("Read every file under `/usr`", seconds(millis(b, 0, "find /usr -xdev -type f -exec cat {} + > /dev/null")))
			put("`rm -rf` the copy", seconds(millis(b, 0, "rm -rf /copy; sync")))

			// Four containers at once, each starting Python ten times.
			const crowd = 4
			var boxes []*box
			for i := range crowd {
				boxes = append(boxes, h.startOn(t, on{sn, interpreter, ""}, fmt.Sprintf("%s-crowd-%d", sn, i), idle))
			}
			var all sync.WaitGroup
			took = timed(func() {
				for _, b := range boxes {
					all.Go(func() { b.must(0, "for i in $(seq 10); do "+imports+"; done") })
				}
				all.Wait()
			})
			put("Python start in four containers at once, each", fmt.Sprintf("%d ms", took.Milliseconds()/10))

			// A database with its data in the container's root.
			const user = 999
			db := h.startOn(t, on{sn, database, ""}, sn+"-postgres", idle)
			// The runtime mounts a tmpfs on /run, over the socket directory
			// the image has there.
			serve := func(b *box) time.Duration {
				b.must(0, "mkdir -p /run/postgresql; chown postgres:postgres /run/postgresql")
				return millis(b, user, "pg_ctl -D /pgdata -l /pgdata/log -w start > /dev/null || { cat /pgdata/log; exit 1; }")
			}
			db.must(0, "mkdir /pgdata; chown postgres:postgres /pgdata")
			put("`initdb`", seconds(millis(db, user, "initdb -D /pgdata -A trust > /dev/null")))
			serve(db)
			db.must(user, "createdb bench")
			put("`pgbench -i -s 20` (load 2M rows)", seconds(millis(db, user, "pgbench -i -s 20 -q bench 2> /dev/null")))
			put("`pgbench -c 4 -T 10` (write transactions)", tps(t, db.must(user, "pgbench -c 4 -j 2 -T 10 bench 2> /dev/null")))
			put("`pgbench -S -c 4 -T 5` (read transactions)", tps(t, db.must(user, "pgbench -S -c 4 -j 2 -T 5 bench 2> /dev/null")))
			db.must(user, "pg_ctl -D /pgdata -m fast -w stop > /dev/null")

			// The loaded database as an image layer, and containers that
			// each start from it.
			db.stop()
			golden := sn + "-golden"
			put("Commit the loaded database as a layer", seconds(timed(func() {
				if err := h.SnapshotService(sn).Commit(h.ctx, golden, db.id); err != nil {
					t.Fatal(err)
				}
			})))
			replica := h.startOn(t, on{sn, database, golden}, sn+"-replica", idle)
			put("Start a database on a copy of the loaded one", fmt.Sprintf("%d ms", serve(replica).Milliseconds()))
			took = millis(replica, user, `psql -qc "update pgbench_accounts set abalance = 1 where aid = 1" bench; psql -qc checkpoint bench`)
			put("First update and checkpoint in the copy", fmt.Sprintf("%d ms", took.Milliseconds()))
			put("`pgbench -c 4 -T 5` in the copy", tps(t, replica.must(user, "pgbench -c 4 -j 2 -T 5 bench 2> /dev/null")))
			if rows := replica.must(user, `psql -Atc "select count(*) from pgbench_accounts" bench`); rows != "2000000" {
				t.Fatalf("the copy has %s rows", rows)
			}
			replica.must(user, "pg_ctl -D /pgdata -m fast -w stop > /dev/null")
		})
	}

	sharing := "page sharing on"
	if !h.shared {
		sharing = "`--unshared`"
	}
	// The server takes io_uring whenever the kernel offers it.
	transport := "`/dev/fuse`"
	if offered, _ := os.ReadFile("/sys/module/fuse/parameters/enable_uring"); strings.HasPrefix(string(offered), "Y") {
		transport = "io_uring"
	}
	text := fmt.Sprintf("firnfs with %s over %s, beside overlayfs on ext4. Server CPU is what the firnfs server used during the row.\n\n%s\n"+
		"Requests the firnfs server answered in each row, and the time it spent in them:\n\n%s",
		sharing, transport, results.markdown(firn, overlay, "server CPU"), requests.String())
	t.Log("\n" + text)
	if summary := os.Getenv("GITHUB_STEP_SUMMARY"); summary != "" {
		file, err := os.OpenFile(summary, os.O_APPEND|os.O_WRONLY|os.O_CREATE, 0644)
		if err == nil {
			fmt.Fprintf(file, "%s\n", text)
			file.Close()
		}
	}
}
