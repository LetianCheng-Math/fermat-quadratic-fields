#!/usr/bin/env bash
# Second, independent computation. Uses Lean and its shared library on Linux.
set -euo pipefail
work="$(mktemp -d)"
root="$PWD"
mkdir -p logs "$work/QuadraticFermat"
cp Replay.lean "$work"
cp QuadraticFermat/Index.lean "$work/QuadraticFermat"
gzip -cd computation/witnesses.csv.gz > "$work/witnesses.csv"
cd "$work"
export LEAN_PATH="$work:${LEAN_PATH:-}"
lean -o QuadraticFermat/Index.olean -c Index.c QuadraticFermat/Index.lean
lean -c Replay.c Replay.lean
P="$(lean --print-prefix)"
gcc -O3 -I"$P/include" -L"$P/lib/lean" -Wl,-rpath,"$P/lib/lean" -o replay Replay.c Index.c -lleanshared -lpthread -lm -ldl
./replay witnesses.csv | tee "$root/logs/replay.log"
# Three deliberately corrupted short inputs exercise independent failure paths.
sed -n '1p; 2s/,3$/,2/p; 2q' witnesses.csv > bad-prime.csv
sed -n '1p; 2s/,3$/,4/p; 2q' witnesses.csv > composite.csv
sed -n '1p; 3p; 3q' witnesses.csv > missing.csv
{
  for f in bad-prime.csv composite.csv missing.csv; do
    if ./replay "$f" 2>&1; then
      echo "Unexpected success on $f"
      exit 1
    fi
  done
  echo 'All three corruptions rejected.'
} | tee "$root/logs/negative-tests.log"
