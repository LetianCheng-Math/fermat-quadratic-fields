import QuadraticFermat.Twelve

noncomputable section
open Real Filter Matrix NumberField
open OAI.NumberTheory.Beal.Spectral OAI.NumberTheory.Transcendence.Arith
open scoped Topology Matrix BigOperators
namespace QuadraticFermat.Local

/-- A vector together with its residue characteristic. -/
structure AtPrime where
  p : ℕ
  [prime : Fact p.Prime]
  z : Fin 2 → PadicAlgCl p

attribute [instance] AtPrime.prime

def AtPrime.fits (a : AtPrime) (F : Flag) := F.FitsLocal a.z

variable {K : Type*} [Field K] [Algebra ℚ K] [Algebra.IsQuadraticExtension ℚ K]
variable {E : Type} [Field E] [NumberField E]
variable {n p : ℕ}

def imageRow (v : FinPlace E) (x : Fin 2 → 𝓞 E) : AtPrime :=
  { p := v.resPrime.val, z := fun i => v.embedding (x i : E) }

def Matches (t : Fibre K p) (v : FinPlace E) (x : Fin 2 → 𝓞 E) :=
  ∃ u : PadicAlgCl t.p, u ≠ 0 ∧ imageRow v x =
    { p := t.p, z := ![u*(1-t.U),u*(t.w-t.w^2*t.U)] }

def sqLength (Y : Fin 2 → ℂ) :=
  (‖Y 0‖^2 + ‖Y 1‖^2 + ‖Y 0+Y 1‖^2)/√3

def archLog (Y : Fin 2 → ℂ) := log (sqLength Y)/2

def archPart (x : Fin 2 → 𝓞 E) :=
  𝔼 σ : E →+* ℂ, archLog (fun i => σ (x i : E))

def rowDelta (x : Fin 2 → 𝓞 E) :=
  ∑ᶠ v : FinPlace E, v.place.weight * delta v (fun j => (x j : E))

/-- Actual integral rows with a distinguished first row. A slot is allowed
to serve any number of automorphisms. -/
structure Rows (E : Type) [Field E] [NumberField E] where
  A : Fin 12 → Fin 2 → 𝓞 E
  nonzero : A 0 ≠ 0
  orbit : ∀ τ : Gal(E/ℚ), ∃ j, ∀ i, (A j i : E) = τ (A 0 i : E)

def Rows.pad (t : Rows E) : Matrix (Fin 12 ⊕ Fin 2) (Fin 2) (𝓞 E) :=
  Matrix.of (Sum.elim t.A (fun _ _ => 0))

structure Sequence (E : Type) [Field E] [NumberField E] (f : Fin n → Fibre K p) where
  places : Fin n ↪ FinPlace E
  mass : ∀ i, (places i).place.weight * log (f i).p = (f i).μ
  rows : ℕ → Rows E
  matchRow : ∀ k i, Matches (f i) (places i) ((rows k).A 0)
  outside : ∀ k v, v ∉ Set.range places →
    ∃ F : Flag, F.Null ∧ F.Fits v (fun i => ((rows k).A 0 i : E))
  b : ℕ → ℂ
  nz : ∀ k, b k ≠ 0
  small : Tendsto b atTop (𝓝 0)
  Y : (E →+* ℂ) → Fin 12 → Fin 2 → ℂ
  complete : ∀ σ, Completion (Y σ)
  approx : ∀ σ j i, Tendsto (fun k => b k * σ ((rows k).A j i : E)) atTop (𝓝 (Y σ j i))

structure Family (E : Type) [Field E] [NumberField E] (f : Fin n → Fibre K p) (H : ℝ)
    extends Sequence E f where
  height : ∀ k, archPart ((rows k).A 0) - rowDelta ((rows k).A 0) = H

namespace Family
variable {f : Fin n → Fibre K p} {H : ℝ} (g : Family E f H)
variable (s : ∀ i, (f i).site.Choice) (w : Fin n → ℝ)
    (hw : ∀ i, ((f i).site.row (s i)).validWeight (w i))

def flags (k : ℕ) (v : FinPlace E) : Flag := by
  classical
  exact if he : ∃ i, g.places i = v then
      (f he.choose).site.flag (s he.choose) (w he.choose) (hw he.choose)
    else (g.outside k v he).choose

lemma selected (k i) :
    g.flags s w hw k (g.places i) = (f i).site.flag (s i) (w i) (hw i) := by
  have he : ∃ j, g.places j = g.places i := ⟨i,rfl⟩
  rw [flags,dite_eq_left he]
  exact congrArg (fun j => (f j).site.flag (s j) (w j) (hw j)) (g.places.injective he.choose_spec)

lemma unused (k v) (h : v ∉ Set.range g.places) :
    (g.flags s w hw k v).Null ∧
      (g.flags s w hw k v).Fits v (fun i => ((g.rows k).A 0 i : E)) := by
  have hn : ¬ ∃ i, g.places i = v := h
  rw [flags,dite_eq_right hn]
  exact (g.outside k v h).choose_spec

variable (fit : ∀ i, FitsAt (f i) (s i) (w i) (hw i))
    (stable : AllStable (fun i => (f i).site) s w hw)
include fit in
lemma fits (k v) : (g.flags s w hw k v).Fits v (fun i => ((g.rows k).A 0 i : E)) := by
  by_cases hv : v ∈ Set.range g.places
  · obtain ⟨i,rfl⟩ := hv
    rw [selected]
    apply fits_of_embedding
    change (imageRow (g.places i) ((g.rows k).A 0)).fits _
    obtain ⟨u,hu,e⟩ := g.matchRow k i
    rw [e]
    exact fit i u hu
  exact (g.unused s w hw k v hv).2

def input (fit : ∀ i, FitsAt (f i) (s i) (w i) (hw i))
    (stable : AllStable (fun i => (f i).site) s w hw) (k : ℕ) : Input E where
  band := band
  x := (g.rows k).A 0
  x_ne_zero := (g.rows k).nonzero
  flag := g.flags s w hw k
  fits := g.fits s w hw fit k
  stable := stable g.places _ (g.selected s w hw k) g.mass
    (fun v h => (g.unused s w hw k v h).1.1)
  finite := (Set.finite_range g.places).subset (fun v hv =>
    by_contra fun h => hv (g.unused s w hw k v h).1)
  m := 12
  L := (g.rows k).pad
  slot := fun τ => .inl ((g.rows k).orbit τ).choose
  slot_eq := fun τ i => ((g.rows k).orbit τ).choose_spec i
  Ldummy := fun _ _ => rfl

lemma input_Xi (k : ℕ) (σ : E →+* ℂ) :
    (g.input s w hw fit stable k).Xi σ = xi (fun j i => σ ((g.rows k).A j i : E)) := by
  ext i j
  let T := (g.rows k).pad.map fun a => σ (a:E)
  change ((1:M₂) + Tᴴ*T) i j = _
  rw [Matrix.add_apply,Matrix.mul_apply,Fintype.sum_sum_type]
  simp [T,Rows.pad,xi]

end Family
end QuadraticFermat.Local
