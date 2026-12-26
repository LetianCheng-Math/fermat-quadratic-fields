# Spectral interface

The ten Lean files under [OAI](OAI) come from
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

The other eight files are unchanged. They include the original
[jet predicates](OAI/NumberTheory/Beal/Jets.lean) and
[spectral definitions](OAI/NumberTheory/Beal/Spectral.lean).
The [upstream inequality](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/OAI/NumberTheory/Beal/SpectralBound/Inequality.lean)
is outside the dependency tree of this companion.
