#!/usr/bin/env bash
set -euo pipefail
# Run with lake env bash check.sh or export the dependency search path.
mkdir -p logs
work="$(mktemp -d)"
mkdir -p "$work/QuadraticFermat"
cp QuadraticFermat/*.lean "$work/QuadraticFermat/"
cp QuadraticFermat.lean Audit.lean Replay.lean upstream.txt "$work/"
cp -r OAI "$work/"
root="$PWD"
cd "$work"
export LEAN_PATH="$work:${LEAN_PATH:-}"
check() {
  printf 'Checking %s\n' "$1"
  lean -j4 -DwarningAsError=true -o "$1.olean" "$1.lean"
}
{
  lean --version
  while read -r f; do
    check "${f%.lean}"
  done < upstream.txt
  for f in Index Descent Classification Constants Gain Weights Upper Cutoffs Height Line Sieve Prime Units QuadraticJet Residue Frobenius Active Flags Inactive Coordinates LocalInput ZeroFlags Site SpectralFlags Normalize Signed Assembly Cover Inputs Primitive IdealHeight Frame Mark BandIntegral Translate Metric Twelve Rows Limits Product Directions Discriminant Archimedean Projective Balance Envelope Places Realization Weak IntegralRows Orbit Phases Slots Extension Rational Reduction Statement; do
    check "QuadraticFermat/$f"
  done
  check QuadraticFermat
  check Replay
  echo 'All modules checked.'
} 2>&1 | tee "$root/logs/build.log"
lean -j4 -DwarningAsError=true Audit.lean | tee "$root/logs/axioms.log"
