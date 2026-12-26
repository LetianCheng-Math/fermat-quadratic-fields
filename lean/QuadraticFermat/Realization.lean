import QuadraticFermat.Places
open Filter
open scoped Topology

open Real NumberField QuadraticFermat.Local
open OAI.NumberTheory.Beal.Spectral
namespace QuadraticFermat.Arithmetic

variable {K : Type*} [Field K] [NumberField K] [Algebra.IsQuadraticExtension ℚ K]
variable {p : ℕ} {x y : K}

/-- Simultaneous arithmetic realization, before any of the height estimates. -/
structure Realization (E : Type) [Field E] [NumberField E] (t : Triple p x y) where
  q : CoverPoint E t
  n : ℕ
  hn : 0 < n
  f : Fin n → Fibre K p
  seq : Local.Sequence E f
  same : q.compatible seq
  matchVal : ∀ i, (seq.places i).abv (q.r^2) = ‖(f i).σ (f i).z‖
  off : ∀ v, v ∉ Set.range seq.places → v.abv (q.r^2) = 1

/-- The archimedean construction only. There is no local compatibility field. -/
structure Approximation (E : Type) [Field E] [NumberField E] (t : Triple p x y) where
  q : CoverPoint E t
  rows : ℕ → Rows E
  same : ∀ k, ∃ d : E, d ≠ 0 ∧ ∀ i, ((rows k).A 0 i:E) = d*q.row i
  b : ℕ → ℂ
  nz : ∀ k, b k ≠ 0
  small : Tendsto b atTop (𝓝 0)
  Y : (E →+* ℂ) → Fin 12 → Fin 2 → ℂ
  complete : ∀ σ, Completion (Y σ)
  approx : ∀ σ j i, Tendsto (fun k => b k * σ ((rows k).A j i : E)) atTop (𝓝 (Y σ j i))

theorem Approximation.realize {E : Type} [Field E] [NumberField E] {t : Triple p x y}
    (a : Approximation E t) (hp : 17 ≤ p) (ho : Odd p) : Nonempty (Realization E t) := by
  obtain ⟨n,hn,P,off⟩ := a.q.support
  choose f he mass val mat using a.q.fibre_at hp ho
  let s : Local.Sequence E (fun i => f (P i)) :=
    { places := P
      mass := fun i => (mass (P i)).symm
      rows := a.rows
      matchRow := fun k i => mat (P i) _ (a.same k)
      outside := fun k v hv => a.q.null_flag (off v hv) (f v) (he v) (val v) _
        (mat v _ (a.same k))
      b := a.b
      nz := a.nz
      small := a.small
      Y := a.Y
      complete := a.complete
      approx := a.approx }
  exact ⟨⟨a.q,n,hn,_,s,a.same,fun i => val (P i),fun v hv => (off v hv).1⟩⟩

theorem Realization.data {E : Type} [Field E] [NumberField E] [IsGalois ℚ E]
    [IsTotallyComplex E] {t : Triple p x y} (r : Realization E t) (σ : Emb K)
    (hp : 0 < p) (good : t.Preferred σ) (sp : SpectralInequality) :
    Nonempty (GlobalData K p (ht σ x y) (D K)) := by
  let g := r.q.family r.seq r.same
  have b := r.q.balance σ (r.q.ideal_formula hp) false
  have c := r.q.balance σ (r.q.ideal_formula hp) true
  have finite := r.q.lower_finite
  rw [c] at finite
  obtain ⟨L⟩ := r.q.lift σ finite
  rw [r.q.flow_sum r.seq r.matchVal r.off false] at b
  rw [r.q.flow_sum r.seq r.matchVal r.off true] at c
  exact ⟨{ size := r.n, fibre := r.f, star := CoverPoint.height r.q.row,
           lift := L, B := good.1.trans_eq b.symm, C := good.2.trans_eq c.symm,
           disc := discriminant_mass g, three := three_mass g, product := g.product r.hn,
           matrices := fun s w hw fit stable => ⟨g.estimates s w hw fit stable sp⟩ }⟩

end QuadraticFermat.Arithmetic
