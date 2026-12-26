# Fermat’s equation over quadratic fields

Lean 4 companion to Letian Cheng’s manuscript. This is a **partial formalization**.
The main theorem is a conditional reduction. It does not establish the classification
unconditionally.

## What the kernel checks

[Statement.lean](QuadraticFermat/Statement.lean) gives the two explicit families, including
both independent signs when the exponent is four. Theorem `families_solve` proves that every
listed pair solves the equation. The converse for arbitrary nonzero projective coordinates
over an arbitrary quadratic extension of the rationals is `main_reduction`, with the three
hypotheses below. [Audit.lean](Audit.lean) prints the signature and dependencies.
The proof library never imports [Replay.lean](Replay.lean).

| Input to `main_reduction` | Remaining obligation |
| --- | --- |
| `ClassicalCases K` | Prove or import the quartic classification, the exclusions at 6 and 9, and the prime classifications at 5, 7, 11 and 13. |
| `ArithmeticInput K` | For a nonunit solution at a prime at least 17, produce the normalized conjugate line, an index at least two, the lattice and height data, and a `GlobalData` construction as detailed below. |
| `FiniteChecks` | Prove in Lean that each ordered primitive line in the bounded search has an exact factorization with a valid modular certificate. The executable check described below provides computational evidence for this input. |

Read [Reduction.lean](QuadraticFermat/Reduction.lean) for the precise quantifiers.
The [axiom report](logs/axioms.log) also prints `GlobalData`, `Fibre` and `Site`, so the
assumptions behind the reduction can be inspected directly.

## Local estimates and the remaining arithmetic

[Normalize](QuadraticFermat/Normalize.lean) starts with a nonzero solution
`x^n + y^n = 1`, where `n ≥ 17`. At any finite place of the base field,
`Fibre.at_place` constructs an embedding, mass and local radicals. For any
choice of the radicals as in `Fibre`, the following steps give the bounds
for every jet in the [pinned spectral interface](UPSTREAM.md).

1. The normalized cases in [Site](QuadraticFermat/Site.lean) follow from the
   equation. With `a = v(−(x/y)^n)`, the two masses before weighting are
   `max(a,0)` and `max(−a,0)`. When `a < 0`, replacing `(r,U)` by
   `(1/r,−U)` preserves the two output coordinates in the corresponding
   chart. The positive valuation threshold is 17 at unramified places
   and 17/2 at ramified places. Discreteness in the unramified case follows
   from the absolute value of the underlying finite place.
2. [QuadraticJet](QuadraticFermat/QuadraticJet.lean) uses the trace and norm
   equation to bound the derivative valuation from below by `a − 1 − v(2)`
   when the element has valuation `a`. [Frobenius](QuadraticFermat/Frobenius.lean)
   and [Residue](QuadraticFermat/Residue.lean) give the residue and scaling
   estimates. At 2, if both the element and its complement are units,
   `two_unit_base` uses the middle coefficient of a primitive quadratic
   relation. It needs no assumption about ramification at 2.
3. [Active](QuadraticFermat/Active.lean), [Coordinates](QuadraticFermat/Coordinates.lean)
   and [Flags](QuadraticFermat/Flags.lean) select a cubic branch and one of six
   directions. [Inactive](QuadraticFermat/Inactive.lean) and
   [ZeroFlags](QuadraticFermat/ZeroFlags.lean) treat the other cases.
   [LocalInput](QuadraticFermat/LocalInput.lean) checks the constants. For active
   places over ramified 2 the offset is +1 and the loss is 3. Over 3 the two
   offsets are −3/2 and −1/2, with loss 1.
4. [SpectralFlags](QuadraticFermat/SpectralFlags.lean) proves `Flag.FitsLocal`
   after any common nonzero rescaling. [Signed](QuadraticFermat/Signed.lean)
   proves `Stable` from the six strict inequalities for a matching family of
   places, with normalized masses and zero weight off that family.
5. [Assembly](QuadraticFermat/Assembly.lean) uses these results to build
   `Comparison`. From the discriminant and 3-adic mass bounds, the total allowance
   is at most `D/4 + 0.52 log 3`. The allowance at a ramified place over 3 is
   `0.25 + 0.52 = 0.77`.

The remaining global step must realize the local fibres simultaneously
using a common point over a number field. Independent local choices do not
give this compatibility. The construction must also supply the lattice and
ideal estimates, the coordinate, discriminant and product formula bounds,
and the matrices with their orbit, spectral and limiting estimates.
This project imports the definitions of the spectral interface.
It has yet to apply the external inequality to the global construction.
The cover identities alone do not supply that construction.

## Proof guide

- [Descent](QuadraticFermat/Descent.lean) and [Classification](QuadraticFermat/Classification.lean)
  handle exponent splitting, descent of primitive sixth roots, and the norm-two obstruction
  via the quadratic characteristic equation and the rational 2-adic valuation.
- [Units](QuadraticFermat/Units.lean) proves the integral-unit case for both real and
  imaginary quadratic fields by a trace recurrence. Its rational-coordinate exclusion
  has a separate, explicit rational Fermat hypothesis.
- [Cover](QuadraticFermat/Cover.lean) proves the cover identities, discriminant and
  off-diagonal Gram sum. [Upper](QuadraticFermat/Upper.lean) proves the archimedean
  inequality and cancellation with the finite contribution from the stated local data.
- [Constants](QuadraticFermat/Constants.lean), [Gain](QuadraticFermat/Gain.lean) and
  [Weights](QuadraticFermat/Weights.lean) prove the numerical bound for the spectral
  constant, the truncated integral formula, all ten entries with margin 0.0015,
  and their extension to larger valuations. Euler's constant is bounded using the
  harmonic sum at 64 and a proved error estimate. All bounds use exact real arithmetic.
- [Height](QuadraticFermat/Height.lean) proves the limiting comparison, stability and
  height inequality from the stated estimates. [Line](QuadraticFermat/Line.lean) and
  [Cutoffs](QuadraticFermat/Cutoffs.lean) prove the determinant bound and all seven
  cutoffs, including `p < 127`. The list of 24 primes is kernel checked.
- [Sieve](QuadraticFermat/Sieve.lean) proves that a successful modular certificate
  excludes every root in a quadratic field. [Prime](QuadraticFermat/Prime.lean)
  proves the line elimination and reconstruction from the cyclotomic factor.

## Reproduce

The toolchain and mathlib commit are pinned. From this directory run

```sh
lake update
lake exe cache get
lake build
lake env lean Audit.lean
```

For a fresh build that treats warnings as errors, run `lake env bash check.sh`.
This bundle was tested with `bash check.sh` using the prebuilt mathlib dependency
path and the indicated Lean toolchain. The results are in [build.log](logs/build.log)
and [axioms.log](logs/axioms.log). Only Lean's standard `propext`, `Classical.choice`
and `Quot.sound` appear in the reports. Explicit premises are part of theorem types
and do not appear in an axiom report.

## Separate finite computation

The compressed [witness table](computation/witnesses.csv.gz) contains the columns
`p,a,b,c,s`. The instrumented [search](computation/witnesses.cpp) is based on
[lines.cpp at 7087ee041deb](https://github.com/LetianCheng-Math/fermat-quadratic-fields/blob/7087ee041debe74d6673f6e1837ad79f91cef54a/lines.cpp).
The [Lean executable](Replay.lean) enumerates the signed primitive triples again,
requires an exact match for every row, expands by the binomial formula over the
integers, checks the exact monic divisions, and then runs the modular coprimality test.
All 943,784 rows passed. The largest witness was 311. The program rejects wrong or
missing records and composite witnesses. See [search](logs/search.log),
[replay](logs/replay.log) and [negative tests](logs/negative-tests.log).

On Linux with GCC and gzip, `bash replay-linux.sh` compiles and runs this check.
Alternatively, use the Lake executable target on systems with a full Lean installation.

```sh
gzip -dc computation/witnesses.csv.gz > witnesses.csv
lake build replay
lake exe replay witnesses.csv
```

To regenerate the witness table, run the following commands from the project root
in a fresh working directory containing the project files.

```sh
g++ -O3 -std=c++17 -fopenmp computation/witnesses.cpp -o witnesses
./witnesses
sha256sum witnesses.csv
```

The uncompressed CSV has SHA-256
`e86d27250f15416a7aa4998779fad9a96649aabf10fdba6a40db29446152e156`.
Executable success is not a kernel proof of `FiniteChecks`. That would also require
proving that the implementation realizes the abstract certificate test and covers the
full index set, and certifying the computation in Lean.
