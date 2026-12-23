#!/usr/bin/env bash
# PostgreSQL, with the filesystem's server killed under it.
#
#   sudo suites/postgres.sh <firnfs binary> [rounds]
#
# A round runs pgbench beside three clients that insert numbers and note each
# commit the database acknowledged, kills the server at a random moment,
# mounts again and starts the database. Fails if an acknowledged number is
# gone, pgbench's balances disagree, or a check of the database finds damage.
. "$(dirname "$0")/rig.sh"

rounds=${2:-6}
bin=$(dirname "$(ls /usr/lib/postgresql/*/bin/pg_ctl | tail -1)")
as_postgres() { (cd / && exec runuser -u postgres -- "$@"); }
sql() { as_postgres "$bin/psql" -qAtX -v ON_ERROR_STOP=1 -c "$1"; }
start() { as_postgres "$bin/pg_ctl" -D "$data" -w -l "$data/log" start >/dev/null || { tail "$data/log"; exit 1; }; }

rig "$1" 4G
data=$vol/data
export PGHOST=$work/run PGDATABASE=bench
install -d -o postgres -m 700 "$data" "$PGHOST"
as_postgres "$bin/initdb" -k -A trust -D "$data" >"$work/initdb.log"
cat >>"$data/postgresql.conf" <<CONF
listen_addresses = ''
unix_socket_directories = '$PGHOST'
max_wal_size = 256MB
checkpoint_timeout = 30s
CONF
start
trap 'kill -9 $(processes) 2>/dev/null || true; unrig' EXIT
as_postgres "$bin/createdb" bench
as_postgres "$bin/pgbench" -i -s 10 -q >"$work/init.log" 2>&1
sql "create table noted (client int, n int, primary key (client, n)); create extension amcheck"

# numbers from $2 up, one commit each. prints a number once it is committed
client() {
    local n=$2
    while :; do
        n=$((n + 1))
        echo "insert into noted values ($1, $n);"
        echo "\\echo $n"
    done | as_postgres "$bin/psql" -qAtX -v ON_ERROR_STOP=1
}

# every process of the database
processes() {
    local postmaster
    postmaster=$(head -1 "$data/postmaster.pid" 2>/dev/null) || return 0
    echo "$postmaster" $(pgrep -P "$postmaster")
}

# the database dies with its disk
kill_both() {
    local all
    all=($(processes))
    kill_server
    kill -9 "${all[@]}" 2>/dev/null || true
    while kill -0 "${all[@]}" 2>/dev/null; do sleep 0.05; done
    rm -f "$PGHOST"/.s.*
}

noted=0
for round in $(seq "$rounds"); do
    base=$((round * 10000000)) running=()
    for c in 1 2 3; do
        client "$c" "$base" >"$work/client$c.log" 2>/dev/null &
        running+=($!)
    done
    as_postgres "$bin/pgbench" -c 4 -T 60 -n >"$work/pgbench.log" 2>&1 &
    running+=($!)
    sleep $((2 + RANDOM % 4)).$((RANDOM % 10))
    kill_both
    wait "${running[@]}" 2>/dev/null || true
    serve
    rm -f "$data/postmaster.pid"
    start
    for c in 1 2 3; do
        last=$(tail -1 "$work/client$c.log")
        want=$((${last:-$base} - base))
        got=$(sql "select count(*) from noted where client = $c and n > $base and n <= $((base + want))")
        [ "$got" = "$want" ] || { echo "round $round: $((want - got)) acknowledged commits are gone"; exit 1; }
        noted=$((noted + want))
    done
    agree=$(sql "select (select sum(abalance) from pgbench_accounts) = (select sum(delta) from pgbench_history)
        and (select sum(tbalance) from pgbench_tellers) = (select sum(bbalance) from pgbench_branches)")
    [ "$agree" = t ] || { echo "round $round: balances disagree"; exit 1; }
done
as_postgres "$bin/pg_amcheck" --heapallindexed bench
as_postgres "$bin/pg_ctl" -D "$data" -m fast stop >/dev/null
as_postgres "$bin/pg_checksums" --check -D "$data" | grep -E 'Bad|scanned'
echo "$rounds kills, $noted acknowledged commits, none lost"
