#!/usr/bin/env bash
# pjdfstest: what POSIX says of the calls that change a tree.
#
#   sudo suites/pjdfstest.sh <firnfs binary>
#
# Fails if a script fails that pjdfstest.known does not list.
. "$(dirname "$0")/rig.sh"

suite=$(pinned pjdfstest https://github.com/pjd/pjdfstest 85a8aea9e685999ef0540392fd80535f873d7ff7)
[ -x "$suite/pjdfstest" ] || (cd "$suite" && autoreconf -ifs && ./configure && make pjdfstest) >&2

rig "$1" 1G
cd "$vol"
prove -r "$suite/tests" >"$work/prove.log" 2>&1 || true
tail -1 "$work/prove.log"
grep '^Files=' "$work/prove.log"
# a script with more passes than it expected is listed too
grep 'Wstat' "$work/prove.log" | grep -vE '\(Wstat: 0 .*Failed: 0\)' |
    sed 's|^.*/tests/\(.*\)\.t .*|\1|' | judge "$here/pjdfstest.known"
