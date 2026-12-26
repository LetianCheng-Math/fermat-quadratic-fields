import QuadraticFermat.Limits
import OAI.NumberTheory.Transcendence.Arith.Place.Product

noncomputable section
open Real Filter NumberField
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Spectral
open OAI.NumberTheory.Transcendence.Arith
open scoped Topology Matrix BigOperators
namespace QuadraticFermat.Local
variable {E : Type} [Field E] [NumberField E]
local notation "Pl" => OAI.NumberTheory.Transcendence.Arith.Place

lemma finite_log (x : E) : Function.HasFiniteSupport (fun v : FinPlace E =>
    v.place.weight * log (v.abv x)) := by
  apply (eventually_cofinite.mp (OAI.NumberTheory.Transcendence.Arith.Place.eventually_iff_fin.mp (OAI.NumberTheory.Transcendence.Arith.Place.eventually_log x))).subset
  intro q h e
  exact h (mul_eq_zero_of_right _ e)

theorem product_formula (x : E) :
    (∑ᶠ v : FinPlace E, v.place.weight * log (v.abv x)) =
      -(𝔼 σ : E →+* ℂ, log ‖σ x‖) := by
  have fin : Function.HasFiniteSupport (fun v : Pl E => v.weight * log (v.abv x)) :=
    Function.HasFiniteSupport.mul_right _ (eventually_cofinite.mp (OAI.NumberTheory.Transcendence.Arith.Place.eventually_log x))
  have pf := OAI.NumberTheory.Transcendence.Arith.Place.product_formula x
  rw [OAI.NumberTheory.Transcendence.Arith.Place.finsum_split fin] at pf
  have h := Emb.expect_place (K:=E) none (fun v => log (v.abv x))
  have f : Function.HasFiniteSupport (fun v : Pl E =>
      if v.base = none then v.weight * log (v.abv x) else 0) := by
    apply fin.subset
    intro v hv he
    exact hv (by simp [show v.weight * log (v.abv x) = 0 from he])
  rw [OAI.NumberTheory.Transcendence.Arith.Place.finsum_split f] at h
  simp only [OAI.NumberTheory.Transcendence.Arith.Place.base_inf,OAI.NumberTheory.Transcendence.Arith.Place.base_fin,ite_true,Option.some_ne_none,ite_false,
    finsum_zero,add_zero] at h
  exact (eq_neg_of_add_eq_zero_right pf).trans (congrArg Neg.neg h.symm)

def dirDet (a : Fin 6) {L : Type*} [Field L] (x y : L) :=
  ((Basis.flag a).u : L)*y - (Basis.flag a).v*x

def tag (a : Fin 6) := decide (3 ≤ a.val)

lemma short_pair (x y : ℂ) : ‖x+y‖^2 ≤ 2*(‖x‖^2 + ‖y‖^2) := by
  have h := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le x y) 2
  nlinarith [sq_nonneg (‖x‖-‖y‖)]

lemma short_diff (x y : ℂ) : ‖x-y‖^2 ≤ 2*(‖x‖^2 + ‖y‖^2) := by
  simpa [sub_eq_add_neg] using short_pair x (-y)

theorem cross_norm (a : Fin 6) (x y : ℂ) :
    3*‖dirDet a x y‖^2 ≤
    2*(if tag a then 3 else 1)*(‖x‖^2+‖y‖^2+‖x+y‖^2) := by
  have h := short_diff (x+y) y
  rw [add_sub_cancel_right] at h
  have k := short_diff (x+y) x
  rw [add_sub_cancel_left] at k
  have f := short_pair (x+y) y
  have g := short_pair (x+y) x
  have e := short_diff x y
  have d := short_pair x y
  fin_cases a <;> norm_num [dirDet,Basis.flag,Basis.base,Basis.rot,tag]

  · linarith
  · linarith
  · rw [add_comm y]; linarith
  · rw [show 2*y+x=x+y+y by ring]; linarith [sq_nonneg ‖x‖]
  · rw [show -y-2*x= -(x+y+x) by ring,norm_neg]; linarith [sq_nonneg ‖y‖]
  · rw [show -y+x=x-y by ring]; linarith [sq_nonneg ‖x+y‖]

lemma at_infinity (a : Fin 6) (z : Fin 2 → ℂ) (nz : dirDet a (z 0) (z 1) ≠ 0) :
    log ‖dirDet a (z 0) (z 1)‖ ≤ archLog z + charge (tag a) := by
  have pos := norm_pos_iff.mpr nz
  have h := cross_norm a (z 0) (z 1)
  let d : ℝ := if tag a then 3 else 1
  have hd : 0 < d := by unfold d; split <;> norm_num
  have hs : 0 < Real.sqrt 3 := by positivity
  have ht : 3*‖dirDet a (z 0) (z 1)‖^2 ≤ 2*d*(Real.sqrt 3*sqLength z) := by
    rwa [sqLength,mul_div_cancel₀ _ hs.ne']
  have hy : 0 < sqLength z :=
    pos_of_mul_pos_right (pos_of_mul_pos_right
      (lt_of_lt_of_le (by positivity) ht) (by positivity)) hs.le
  have le := Real.log_le_log (by positivity) ht
  rw [log_mul (by norm_num) (by positivity),log_pow,log_mul (by positivity) (by positivity),
    log_mul (by norm_num) hd.ne',log_mul hs.ne' hy.ne',log_sqrt (by norm_num)] at le
  push_cast at le
  unfold archLog charge
  unfold d at le
  by_cases ha : tag a = true
  · rw [ite_eq_left ha] at le ⊢; linarith
  · rw [ite_eq_right ha] at le ⊢; rw [log_one] at le; linarith

def spanSize (v : FinPlace E) (z : Fin 2 → E) := max (v.abv (z 0)) (v.abv (z 1))

lemma int_linear (v : FinPlace E) (a b : ℤ) (z : Fin 2 → E) :
    v.abv ((a:E)*z 1 - b*z 0) ≤ spanSize v z := by
  have int (x : ℤ) : v.abv (x:E) ≤ 1 := by simpa using v.abv_le_one (x:𝓞 E)
  rw [sub_eq_add_neg]
  apply le_trans (v.isNonarchimedean ..)
  rw [map_neg_eq_map,map_mul,map_mul]
  exact max_le ((mul_le_of_le_one_left (v.abv.nonneg _) (int a)).trans (le_max_right ..))
    ((mul_le_of_le_one_left (v.abv.nonneg _) (int b)).trans (le_max_left ..))

lemma pivot_le (v : FinPlace E) (F : Flag) (z : Fin 2 → E) :
    v.abv (F.pivot z) ≤ spanSize v z := by
  rw [Flag.pivot,show z 0 * (F.β 1:E) - z 1 * (F.β 0:E) =
      -((F.β 0:E)*z 1 - (F.β 1:E)*z 0) by ring,map_neg_eq_map]
  exact int_linear ..

lemma slope_height (v : FinPlace E) (F : Flag) (z : Fin 2 → E)
    (hf : F.Fits v z) (hn : F.cross z ≠ 0) :
    F.c ≤ -log (v.abv (F.cross z)) - delta v z := by
  have pos := v.abv.pos hn
  have pn := v.abv.pos hf.1
  have vp : (0:ℝ) < log v.resPrime.val :=
    log_pos (by exact_mod_cast v.resPrime.property.one_lt)
  have h := hf.2.val
  unfold VBound at h
  rw [FinPlace.norm_embedding,Flag.slope,map_div₀] at h
  have e := Real.log_le_log (div_pos pos pn) h
  rw [log_div pos.ne' pn.ne',Real.log_rpow (by exact_mod_cast v.resPrime.property.pos :
    (0:ℝ) < v.resPrime.val),neg_mul,div_mul_cancel₀ _ vp.ne'] at e
  change F.c ≤ _ - -log (spanSize v z)
  linarith only [e,Real.log_le_log pn (pivot_le v F z)]

lemma subfamily {ι : Type*} {n : ℕ} (P : Fin n ↪ ι) {g : ι → ℝ}
    (fin : Function.HasFiniteSupport g) (nn : ∀ v, 0 ≤ g v) :
    (∑ i, g (P i)) ≤ ∑ᶠ v, g v := by
  classical
  let t := Finset.univ.map P
  let u := t ∪ fin.toFinset
  have incl : Function.support g ⊆ (u : Set ι) :=
    fun v h => Finset.mem_union_right _ (fin.mem_toFinset.mpr h)
  rw [finsum_eq_sum_of_support_subset _ incl, ← Finset.sum_map]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_union_left) (fun i _ _ => nn i)

def defect (a : Fin 6) (x : Fin 2 → 𝓞 E) (v : FinPlace E) :=
  -log (v.abv (dirDet a (x 0:E) (x 1:E))) - delta v (fun i => (x i:E))

lemma defect_pos {a : Fin 6} {x : Fin 2 → 𝓞 E} (hne : dirDet a (x 0:E) (x 1:E) ≠ 0)
    (v : FinPlace E) : 0 ≤ defect a x v := by
  have le := Real.log_le_log (v.abv.pos hne)
    (int_linear v (Basis.flag a).u (Basis.flag a).v (fun i => (x i:E)))
  exact sub_nonneg.mpr (neg_le_neg le)

set_option maxHeartbeats 480000 in
lemma determinant_sum {n : ℕ} (P : Fin n ↪ FinPlace E) (a : Fin 6)
    (x : Fin 2 → 𝓞 E) (hx : x ≠ 0) (hne : dirDet a (x 0:E) (x 1:E) ≠ 0) :
    (∑ i, (P i).place.weight * defect a x (P i)) ≤
      archPart x - rowDelta x + charge (tag a) := by
  let z := dirDet a (x 0:E) (x 1:E)
  have fa := finite_log z
  have fb := finite_delta x hx
  let A := fun v : FinPlace E => v.place.weight * log (v.abv z)
  let B := fun v : FinPlace E => v.place.weight * delta v (fun i => (x i:E))
  have e (v : FinPlace E) : v.place.weight * defect a x v = -(A v+B v) := by
    unfold A B defect z; ring
  have sub := subfamily P (g:=fun v => -(A v+B v))
    (fa.add fb).neg (fun v => by
      rw [← e]
      exact mul_nonneg v.place.weight_pos.le (defect_pos hne _))
  simp_rw [e]
  refine sub.trans ?_
  rw [finsum_neg_distrib,finsum_add_distrib fa fb,product_formula]
  have arch : (𝔼 σ : E →+* ℂ, log ‖σ z‖) ≤ archPart x + charge (tag a) := by
    have b (σ : E →+* ℂ) : log ‖σ z‖ ≤
        archLog (fun i => σ (x i:E)) + charge (tag a) := by
      have eq : σ z = dirDet a (σ (x 0:E)) (σ (x 1:E)) := by simp [z,dirDet]
      have he := (map_ne_zero σ).mpr hne
      change σ z ≠ 0 at he
      rw [eq] at he ⊢
      exact at_infinity a (fun i => σ (x i:E)) he
    have t := Finset.expect_le_expect (s:=Finset.univ) (fun σ _ => b σ)
    rw [Finset.expect_add_distrib,Fintype.expect_const] at t
    exact t
  unfold rowDelta
  linarith only [arch]
end QuadraticFermat.Local
