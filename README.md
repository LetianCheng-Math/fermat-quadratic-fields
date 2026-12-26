# Fermat's equation over quadratic fields

**Letian Cheng** · Research draft · 17 December 2026

[Read the paper](QuadraticFermat.pdf) · [LaTeX source](fermat.tex) · [Lean companion](lean/README.md) · [Proof audit](lean/logs/axioms.log) · [Earlier conditional draft](https://github.com/LetianCheng-Math/fermat-quadratic-fields/blob/6c7919c7986d0d8d4c492285e22a7430dc15586a/QuadraticFermat.pdf)

This draft proposes a classification of solutions of $x^n+y^n=1$ with $xy\ne 0$ over all real and imaginary quadratic fields for $n\ge 4$. Up to exchanging the coordinates, the list is as follows.

- For $n=4$ over $\mathbb{Q}(\sqrt{-7})$, the two coordinates are $(1+\sqrt{-7})/2$ and $(1-\sqrt{-7})/2$, with independent signs.
- For $\gcd(n,6)=1$ over $\mathbb{Q}(\sqrt{-3})$, the coordinates are the two primitive sixth roots of unity.

The new argument treats prime exponents $p\ge 17$. The small exponents use the classical results cited in the paper. The proof uses a spectral inequality already formalised in Lean. The deduction for quadratic fields is partially formalised. The draft has not been independently refereed.

## Lean companion

The [Lean project](lean/README.md) proves the full [arithmetic reduction](lean/QuadraticFermat/Reduction.lean) from the general spectral inequality. It constructs the fractional ideal lattice, the global and local heights, and the twelve integral rows with their Galois slots. The [rational case](lean/QuadraticFermat/Rational.lean) follows from the same height comparison over the third cyclotomic field.

The [classification](lean/QuadraticFermat/Statement.lean) remains conditional. For exponents divisible by a prime at least 127, `large_prime_factor` uses only the [external spectral inequality](lean/UPSTREAM.md). For all exponents at least 4, `global_reduction` also uses the seven classical cases and a finite certificate statement. The [audit](lean/logs/axioms.log) prints the exact types. A [separate executable](lean/Replay.lean) checked [943,784 records](lean/logs/replay.log) outside the kernel.

## What changed

The draft cites the Lean theorem OAI.NumberTheory.Beal.Spectral.inequality at revision d8a83e95f2784780115951f4e26343f0de305676. It does not assume the written spectral height corollary or the first-coefficient lemma from the earlier draft.

- Lemma 4.1 proves local bounds for every jet, using the different as in Mok and Zheng, Lemma 6. The derivation lives on the localisation of the global integer ring. It is not extended by continuity.
- Theorem 3 is the translation of the Lean input on the band [1,3). Proposition 4.2 fills the matrix with two complete fibres, allowing an additive term of 0.5343.
- Proposition 5.1 supplies both lower and upper bounds on the weights. Section 6 uses the product formula to check strict stability before applying the comparison.
- Proposition 2.2 has constant 2.002. Corollary 2.3 and equation (3) give the new cutoffs. The two searches use deliberately different eliminated variables and handle tied coefficients differently.

## Reproduction

Run the following commands in this directory. Use a LaTeX installation with the packages listed in the source. Python 3.10 or newer and a C++17 compiler are sufficient for the primary numerical checks. Keep assertions enabled.

    pdflatex -halt-on-error -jobname=QuadraticFermat fermat.tex
    pdflatex -halt-on-error -jobname=QuadraticFermat fermat.tex
    python bounds.py
    g++ -std=c++17 -O3 -fopenmp lines.cpp -o lines
    ./lines

The helper `python layout.py` runs both LaTeX passes in a temporary directory. On Windows the executable is lines.exe. OpenMP is optional. Omit -fopenmp for serial execution. The sieve uses only integer operations. It returns a nonzero exit status on an unresolved case. Expected output includes 943784 tests, no unresolved cases and maximum witness 311. For each prime the loop omits one redundant pattern with a=c and b=-c, which has an equivalent line after swapping x and y.

For the separate lower sums with Arb interval arithmetic and independent integer factorisations install python-flint 0.9.0 in a suitable environment and run

    python audit.py
    python factor.py

The latter uses six processes. It checks 943808 polynomials, including the extra pattern at each of 24 primes. Every irreducible quadratic factor is T^2+T+1. The printed decimal digits in bounds.log are illustrative. Its comparisons use rational bounds.

## External theorem

See the [Lean theorem](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/OAI/NumberTheory/Beal/SpectralBound/Inequality.lean) and its [definitions](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/OAI/NumberTheory/Beal/Spectral.lean).
The [MIT verification report](https://math.mit.edu/~drew/beal/) describes the scope of the Lean checks.

The optional command below reads six public source files and the MIT module replay report over the network. It checks SHA-256 digests after LF line normalisation and tests the list in modules.txt against the report. The list was obtained by following explicit OAI imports in the local source tree from OAI.NumberTheory.Beal.SpectralBound.Inequality.

    python check_input.py

The script does not invoke Lean or recheck a kernel proof. The MIT report concerns the earlier Lean project. It does not certify the translation in this paper, the new argument or the finite sieve.

## Review priorities

Check the normalisations of Flag.psi, Flag.fee, Input.j and Input.Bound against the Lean definitions. Check that the twelve rows supply all slots after the simultaneous rescaling, including when the Galois orbit is smaller than a fibre. In the local calculation pay particular attention to the jet quantifier at 2 and 3. Finally check that the cutoff table and the removal of known factors agree with the enumeration.
