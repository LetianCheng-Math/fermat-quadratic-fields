import QuadraticFermat.Frame
import Mathlib.NumberTheory.NumberField.Discriminant.Different
import QuadraticFermat.Directions

noncomputable section
open Real NumberField Module
open OAI.NumberTheory.Transcendence.Arith
open scoped BigOperators
namespace QuadraticFermat.Arithmetic
variable {K : Type*} [Field K] [NumberField K] [Algebra.IsQuadraticExtension ℚ K]

omit [Algebra.IsQuadraticExtension ℚ K] in
private lemma integral_product (σ : Emb K) (u : K) (hu : IsIntegral ℤ u) :
    ∃ n : ℤ, σ 0 u * σ 1 u = (n:ℂ) := by
  obtain ⟨n,hn⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral
    (Algebra.isIntegral_norm ℚ hu)
  have e := Algebra.norm_eq_prod_embeddings ℚ ℂ u
  rw [← Equiv.prod_comp σ,Fin.prod_univ_two,← hn] at e
  exact ⟨n,by simpa using e.symm⟩

/-- In degree two the discriminant differs from a square by a multiple of four. -/
lemma discr_shape (K : Type*) [Field K] [NumberField K] [Algebra.IsQuadraticExtension ℚ K] :
    ∃ a b : ℤ, discr K = a^2 - 4*b := by
  classical
  let σ := embeddings K
  let e := Fintype.equivOfCardEq (show Fintype.card (Free.ChooseBasisIndex ℤ (𝓞 K)) =
      Fintype.card (Fin 2) by
    rw [Fintype.card_fin,← finrank_eq_card_basis (integralBasis K),
      Algebra.IsQuadraticExtension.finrank_eq_two])
  let B := (integralBasis K).reindex e
  let u := B 0
  let v := B 1
  have integr (i : Fin 2) : IsIntegral ℤ (B i) := by
    unfold B
    rw [Basis.reindex_apply,
      integralBasis_apply]
    exact (RingOfIntegers.basis K (e.symm i)).property
  obtain ⟨a,ha⟩ := integral_product σ u (integr 0)
  obtain ⟨b,hb⟩ := integral_product σ v (integr 1)
  obtain ⟨c,hc⟩ := integral_product σ (u+v) ((integr 0).add (integr 1))
  have h := Algebra.discr_eq_det_embeddingsMatrixReindex_pow_two ℚ ℂ B σ
  have r : Algebra.discr ℚ B = (discr K : ℚ) := by
    unfold B; rw [Basis.coe_reindex,Algebra.discr_reindex,coe_discr]
  rw [r,Matrix.det_fin_two] at h
  change _ = (σ 0 u*σ 1 v-σ 1 u*σ 0 v)^2 at h
  refine ⟨c-a-b,a*b,?_⟩
  apply Int.cast_injective (α:=ℂ)
  push_cast
  rw [← ha,← hb,← hc,map_add,map_add]
  have eq : (discr K:ℂ) = (σ 0 u*σ 1 v-σ 1 u*σ 0 v)^2 := by simpa using h
  rw [eq]
  ring

theorem dyadic (K : Type*) [Field K] [NumberField K] [Algebra.IsQuadraticExtension ℚ K]
    (h : (2:ℤ) ∣ discr K) : (4:ℤ) ∣ discr K := by
  obtain ⟨a,b,e⟩ := discr_shape K
  have f : (2:ℤ) ∣ a^2 := by omega
  have g : (2:ℤ) ∣ a := Int.prime_two.dvd_of_dvd_pow f
  obtain ⟨k,rfl⟩ := g
  exact ⟨k^2-b, by rw [e]; ring⟩

open QuadraticFermat.Local
variable {p : ℕ}

omit [Algebra.IsQuadraticExtension ℚ K] in
theorem ramified_divides (t : Fibre K p) (hr : t.ram = true) :
    (t.p : ℤ) ∣ discr K := by
  obtain ⟨nf,v,he,_,h⟩ := t.realizes
  by_contra bad
  have un := (NumberField.not_dvd_discr_iff_forall_mem K (𝓞 K)
    (Nat.prime_iff_prime_int.mp t.prime.out)).mp bad v.asIdeal inferInstance
    (by rw [Int.cast_natCast,← he]; exact v.resPrime_mem)
  have e : v.e = 1 := Ideal.ramificationIdx_eq_one_of_isUnramifiedAt
  have := h.mpr e
  simp [hr] at this


variable {E : Type} [Field E] [NumberField E] {n : ℕ}

lemma integer_mass (P : Fin n ↪ FinPlace E) (m : ℕ) (hm : m ≠ 0)
    (k : Fin n → ℕ) (hd : ∀ i, (P i).resPrime.val ^ (k i) ∣ m) :
    (∑ i, (P i).place.weight * log (P i).resPrime.val * k i) ≤ log m := by
  have val (v : FinPlace E) (a : ℕ) : v.abv (a:E) ≤ 1 := by simpa using v.abv_le_one (a:𝓞 E)
  have pos (v : FinPlace E) := v.abv.pos (show (m:E) ≠ 0 by exact_mod_cast hm)
  let F (v : FinPlace E) := -(v.place.weight * log (v.abv (m:E)))
  have bound := subfamily P (g:=F) (finite_log (m:E)).neg
    (fun v => neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos v.place.weight_pos.le
      (log_nonpos (pos v).le (val v m))))
  have total : (∑ᶠ v, F v) = log m := by
    unfold F
    rw [finsum_neg_distrib,product_formula,neg_neg]
    simp
  rw [total] at bound
  refine le_trans (Finset.sum_le_sum ?_) bound
  intro i _
  let v := P i
  obtain ⟨a,ha⟩ := hd i
  have lt : v.abv (m:E) ≤ (v.resPrime.val:ℝ)⁻¹ ^ (k i) := by
    rw [ha,Nat.cast_mul,Nat.cast_pow,map_mul,map_pow,FinPlace.abv_resPrime]
    exact mul_le_of_le_one_right (by positivity) (val v a)
  have aux := Real.log_le_log (pos v) lt
  rw [log_pow,log_inv] at aux
  change v.place.weight * log v.resPrime.val * k i ≤ -(v.place.weight * log (v.abv (m:E)))
  linarith only [mul_le_mul_of_nonneg_left aux v.place.weight_pos.le]

variable {f : Fin n → Fibre K p} {H : ℝ}

omit [NumberField K] [Algebra.IsQuadraticExtension ℚ K] in
lemma res_match (g : Family E f H) (i : Fin n) :
    (g.places i).resPrime.val = (f i).p := by
  obtain ⟨u,_,e⟩ := g.matchRow 0 i
  exact congrArg AtPrime.p e

theorem discriminant_mass (g : Family E f H) :
    (∑ i, (f i).site.μ * (f i).site.discCost) ≤ D K := by
  let k (i : Fin n) : ℕ := if (f i).ram then (if (f i).p = 2 then 2 else 1) else 0
  have hd (i : Fin n) : (g.places i).resPrime.val ^ k i ∣ (discr K).natAbs := by
    rw [res_match g]
    unfold k
    split
    · next hr =>
      have h := ramified_divides (f i) hr
      apply Int.natCast_dvd.mp
      split
      · next he =>
        rw [he] at h ⊢
        exact dyadic K h
      · simpa using h
    · simp
  have h := integer_mass g.places _ (Int.natAbs_ne_zero.mpr (discr_ne_zero K)) k hd
  refine le_trans (le_of_eq (Finset.sum_congr rfl ?_)) h
  intro i _
  rw [res_match g,g.mass]
  change (f i).μ*(if (f i).ram then (if (f i).p=2 then (2:ℝ) else 1) else 0) = _
  simp [k]

theorem three_mass (g : Family E f H) :
    (∑ i, (f i).site.μ * (f i).site.threeCost) ≤ log 3 := by
  let k (i : Fin n) : ℕ := if (f i).p = 3 then 1 else 0
  have hd (i : Fin n) : (g.places i).resPrime.val ^ k i ∣ 3 := by
    rw [res_match g]; unfold k
    split <;> simp_all
  have h := integer_mass g.places 3 (by decide) k hd
  norm_num only [Nat.cast_ofNat] at h
  refine le_trans (le_of_eq (Finset.sum_congr rfl ?_)) h
  intro i _
  rw [res_match g,g.mass]
  change (f i).μ*(if (f i).p=3 then (1:ℝ) else 0) = _
  simp [k]
end QuadraticFermat.Arithmetic
