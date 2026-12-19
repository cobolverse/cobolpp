#!/bin/sh
# run-example.sh FILE.cobpp: translate, compile, run (output and exit code on stdout/stderr)
set -e
here=$(cd "$(dirname "$0")" && pwd)
f=$1
tmp=$(mktemp -d)
"$here/target/debug/cobolpp" "$f" -o "$tmp/prog.cob"
cobc -x -o "$tmp/prog" "$tmp/prog.cob" 2>&1 | grep -v -e _FORTIFY_SOURCE -e 'location of the previous' >&2 || true
set +e
"$tmp/prog"
rc=$?
rm -rf "$tmp"
exit $rc
