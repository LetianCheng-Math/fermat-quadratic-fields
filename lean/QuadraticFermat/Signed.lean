import QuadraticFermat.SpectralFlags
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Spectral
open OAI.NumberTheory.Transcendence.Arith
open scoped Matrix
open scoped Classical
noncomputable section
namespace QuadraticFermat.Local

theorem six_distinct (i j : Fin 6) (hn : i ≠ j) :
    (Basis.flag i).u * (Basis.flag j).v - (Basis.flag j).u * (Basis.flag i).v ≠ 0 := by
  revert i j
  decide +kernel

def parallel {E : Type} [Field E] (i : Fin 6) (z : Fin 2 → E) : Prop :=
  (Basis.flag i).u*z 1 - (Basis.flag i).v*z 0 = 0

lemma unique_parallel {E : Type} [Field E] [CharZero E] {z : Fin 2 → E} (hz : z ≠ 0)
    {i j : Fin 6} (hi : parallel i z) (hj : parallel j z) : i=j := by
  by_contra hn
  let t : E := (Basis.flag i).u * (Basis.flag j).v - (Basis.flag j).u * (Basis.flag i).v
  have ht : t ≠ 0 := by unfold t; exact_mod_cast six_distinct i j hn
  unfold parallel at hi hj
  apply hz
  funext k
  apply (mul_eq_zero.mp (show t*z k=0 from ?_)).resolve_left ht
  unfold t
  rcases (show k=0 ∨ k=1 by omega) with rfl|rfl
  · linear_combination (Basis.flag j).u*hi - (Basis.flag i).u*hj
  · linear_combination (Basis.flag j).v*hi - (Basis.flag i).v*hj

def band : Band := ⟨1,3,by norm_num,by norm_num⟩

variable {K : Type*} [Field K] {n : ℕ}
variable (v : Fin n → Site K) (s : ∀ i, (v i).Choice) (w : Fin n → ℝ)
    (hw : ∀ i, ((v i).row (s i)).validWeight (w i))

/-- The flags at the remaining places have zero weight. -/
def AllStable (hw : ∀ i, ((v i).row (s i)).validWeight (w i)) : Prop :=
  ∀ {E : Type} [Field E] [NumberField E] (places : Fin n ↪ FinPlace E)
    (F : FinPlace E → Flag), (∀ i, F (places i) = (v i).flag (s i) (w i) (hw i)) →
    (∀ i, (places i).place.weight * Real.log (v i).p = (v i).μ) →
    (∀ q, q ∉ Set.range places → (F q).w = 0) → Stable band F

theorem signed_stability (h : ∀ a : Fin 6, 2/3 < (∑ i, (v i).μ * w i)/2 -
    ∑ i, if (s i).i = a then (v i).μ * w i else 0) : AllStable v s w hw := by
  intro E _ _ places F matchF mass outside
  let margin := fun a : Fin 6 => (∑ i, (v i).μ * w i)/2 -
    ∑ i, if (s i).i = a then (v i).μ * w i else 0
  obtain ⟨a,_,least⟩ := Finset.exists_min_image Finset.univ margin Finset.univ_nonempty
  refine ⟨margin a, ?_, ?_⟩
  · rw [show band.width = 2/3 by norm_num [band,Band.width]]
    exact h a
  intro z hz
  obtain ⟨b,key⟩ : ∃ b : Fin 6, ∀ i, parallel i z → i=b := by
    by_cases ex : ∃ i, parallel i z
    · obtain ⟨i,hp⟩ := ex
      exact ⟨i,fun _ he => unique_parallel hz he hp⟩
    · exact ⟨0,fun i hi => (ex ⟨i,hi⟩).elim⟩
  let f := fun q : FinPlace E => q.place.weight *
    (if (F q).cross z=0 then -(F q).w/2 else (F q).w/2)
  have supp : Function.support f ⊆ (Finset.univ.map places : Finset (FinPlace E)) := by
    intro q hq
    by_contra bad
    have no : q ∉ Set.range places := by
      rintro ⟨i,rfl⟩
      exact bad (Finset.mem_map.mpr ⟨i,Finset.mem_univ _,rfl⟩)
    exact hq (by simp [f,outside q no])
  rw [finsum_eq_sum_of_support_subset f supp,Finset.sum_map]
  apply (least b (Finset.mem_univ _)).trans
  unfold margin
  rw [Finset.sum_div,← Finset.sum_sub_distrib]
  apply Finset.sum_le_sum
  intro i _
  have nz := mul_nonneg (v i).mass ((v i).weight_nonneg (s i) (hw i))
  have fw : (places i).place.weight*(F (places i)).w = (v i).μ*w i := by
    rw [matchF,← mass i]
    change _ * (w i * Real.log (v i).p) = _
    ring
  have par (eq : (F (places i)).cross z = 0) : (s i).i=b := by
    apply key
    rw [matchF] at eq
    change ((s i).basis.u:E)*z 1 - (s i).basis.v*z 0=0 at eq
    rw [(s i).sameU,(s i).sameV] at eq
    exact eq
  unfold f
  by_cases e : (F (places i)).cross z = 0
  · rw [ite_eq_left e,ite_eq_left (par e)]
    linarith only [fw]
  · rw [ite_eq_right e]
    split <;> linarith only [fw,nz]

end QuadraticFermat.Local
