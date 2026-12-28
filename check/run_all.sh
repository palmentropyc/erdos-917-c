#!/bin/sh
# Reproduces every check.  Needs Python 3.10+, numpy and networkx (verify_plain.py needs only the standard library).
# usage: check/run_all.sh [python]      two to ten minutes, one process at a time, less than 1 GB
cd "$(dirname "$0")" || exit 1
PY=${1:-python3}
mkdir -p ../logs
fail() { echo "run_all: FAILED at $1"; exit 1; }
for c in chain plain; do
  "$PY" verify_plain.py cert_$c.json > ../logs/plain_$c.log 2>&1 || fail "verify_plain $c"; cat ../logs/plain_$c.log
  "$PY" verify_arrays.py cert_$c.json > ../logs/arrays_$c.log 2>&1 || fail "verify_arrays $c"; cat ../logs/arrays_$c.log
done
"$PY" controls.py cert_chain.json > ../logs/controls.log 2>&1 || fail controls; cat ../logs/controls.log
"$PY" test_lemmas.py 1 25 > ../logs/lemmas.log 2>&1 || fail "test_lemmas"; cat ../logs/lemmas.log
echo "run_all: EVERYTHING AS EXPECTED"
