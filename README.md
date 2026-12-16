# Fermat's equation over quadratic fields

**Letian Cheng** · 16 December 2026 · Conditional research draft

[Read the paper](QuadraticFermat.pdf) · [LaTeX source](fermat.tex)

The note gives a conditional classification of nonzero projective solutions over all real and imaginary quadratic fields for every exponent at least four. The new argument in this draft concerns primes at least 17. The other cases use the classical results cited in the note.

## Scope and assumptions

The deduction assumes the following two preprint statements. The links fix a single source revision. The SHA-256 values below refer to the raw bytes of each linked TeX source.

* [Absolute spectral height inequalities on the projective line](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Absolute-spectral-height-inequalities-on-the-projective-line-December-14-2026/build/main.tex), Corollary 3.5, two layers on one interval. Use the positive sign at T = 3 and divide the inequality by two.
  `4d673ba425def965b955bb45a11b4313a7dc436b6a56e2169c65fb58eb5eb98e`
* [Beal's conjecture and primes of order three](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Beals-conjecture-and-primes-of-order-three-December-14-2026/build/main.tex), Lemma 4.1 on first-order coefficients. The construction of the auxiliary point follows section 3.
  `186ac2dc0717c50f642fd5b5fdaaec4adc0c780364b2fba8fad68e2726288c8a`

The integer assertion of Beal's conjecture alone does not supply the height inequality for algebraic points. This draft does not establish either external input. The proof has not been formally verified or externally refereed. No priority claim is made. The question of points of degree greater than two remains outside the argument.

## Reading guide

1. Page 2 uses the discriminant of the coordinate ideal to eliminate the field term. The remaining height coefficient at p = 17 is 49/6000.
2. Page 3 uses the norm of a sum when the smallest coordinates at the two real embeddings differ. This loses at most one copy of the height in the estimate for the second measured term.
3. Pages 4–7 establish the proposed height inequality. The sensitive steps for review are the scaling of the external comparison, admissibility of the local coordinates and first coefficients at 2 and 3, and the charge allowed at a ramified prime.
4. Page 8 reduces the problem to finitely many integer polynomials. The programs verify that calculation and the numerical inequalities. The reduction itself needs mathematical review.

## Reproduction

Use Python 3.10 or later without the -O flag. The first two checks need only a Python interpreter and a C++17 compiler. Keep C++ assertions enabled. In PowerShell, use `.\lines.exe` for the executable.

```sh
python bounds.py
g++ -std=c++17 -O3 lines.cpp -o lines
./lines
```

* `bounds.log` records a sample run. The comparisons use outward rational bounds. The decimals in the log are rounded for display.
* `checks.txt` records 41,712 modular tests on primitive lines with nonzero coefficients of absolute value at most 16. No case remains open in that list. The largest witness prime found is 223.
* For a separate exact factorization with a different choice of eliminated coordinate, run the following in a suitable Python environment.

```sh
python -m pip install python-flint==0.9.0
python audit.py
python factor.py
```

The separate check in `audit.py` verifies all six target directions over the Eisenstein integers, computes the archimedean constant with Arb balls, and lower-bounds each local integral using 262,144 cells. This calculation does not use the analytic breakpoints in `bounds.py`. See `audit.log`.

The output in `factor.log` counts 41,728 inputs. This enumeration retains one redundant sign pattern for each of the 16 primes. Every integer polynomial is reconstructed from the returned factorization. The only irreducible quadratic factor found is T² + T + 1.

## Building the manuscript

Run `pdflatex fermat.tex` twice for a plain copy. For the supplied running heads use a fresh build directory containing the source and layout.py. The latter requires the Python packages reportlab and pypdf.

```sh
pdflatex -jobname=typeset "\def\barepages{1}\input{fermat.tex}"
pdflatex -jobname=typeset "\def\barepages{1}\input{fermat.tex}"
python layout.py
```
