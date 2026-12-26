# Spectral interface

The twelve Lean files under [OAI](OAI) come from
[openai/math](https://github.com/openai/math/tree/d8a83e95f2784780115951f4e26343f0de305676/lean/OAI)
at commit `d8a83e95f2784780115951f4e26343f0de305676`. They are distributed
under the [Apache License 2.0](LICENSE-OAI). See [upstream.txt](upstream.txt)
for the file list in compilation order. The paths are relative to the
upstream `lean` directory.

Two files have compatibility changes for Lean 4.35.0-rc2 and the mathlib
revision in [lakefile.toml](lakefile.toml).

- [Defs.lean](OAI/NumberTheory/Transcendence/Arith/Place/Defs.lean) lets
  typeclass inference supply finite generation in `e_pos` and `f_pos`.
- [Value.lean](OAI/NumberTheory/Transcendence/Arith/Place/Value.lean) closes
  `toNNReal_exp` by definitional equality.

The other ten files are unchanged. They include the original
[jet predicates](OAI/NumberTheory/Beal/Jets.lean) and
[spectral definitions](OAI/NumberTheory/Beal/Spectral.lean).
The [upstream inequality](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/OAI/NumberTheory/Beal/SpectralBound/Inequality.lean)
is outside the dependency tree of this companion.

## Boundary of the proof

The companion uses Lean 4.35.0-rc2. The pinned upstream project specifies
[Lean 4.34.1](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/lean-toolchain).
The two additional arithmetic modules in this revision are
[Adelic/Defs](OAI/NumberTheory/Transcendence/Arith/Adelic/Defs.lean)
and [Place/Product](OAI/NumberTheory/Transcendence/Arith/Place/Product.lean).

The exact parameter supplied to [arithmetic_input](QuadraticFermat/Reduction.lean)
is `OAI.NumberTheory.Beal.Spectral.SpectralInequality`. It quantifies over
every totally complex Galois number field and spectral input. The proof
constructs such an input for each approximating matrix in
[Rows](QuadraticFermat/Rows.lean) and applies the parameter in
[Limits](QuadraticFermat/Limits.lean). The upstream declaration with that
type is `OAI.NumberTheory.Beal.Spectral.inequality`. This repository checks
the implication separately. Its [audit](logs/axioms.log) prints the type
before listing axiom dependencies.
