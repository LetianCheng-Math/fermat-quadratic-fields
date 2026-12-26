import QuadraticFermat.Balance
import Mathlib.NumberTheory.Height.NumberField
open NumberField Real FractionalIdeal
open OAI.NumberTheory.Transcendence.Arith hiding Emb
open QuadraticFermat.Local
open scoped nonZeroDivisors BigOperators Matrix
noncomputable section
namespace QuadraticFermat.Arithmetic
variable {K : Type*} [Field K] [NumberField K]

def localMax (x y : K) (v : FinPlace K) := max (max (v.abv x) (v.abv y)) 1

lemma localMax_finite (x y : K) : Function.HasFiniteSupport
    (fun v : FinPlace K => log (localMax x y v)) := by
  have e (z : K) := OAI.NumberTheory.Transcendence.Arith.Place.eventually_iff_fin.mp
    (OAI.NumberTheory.Transcendence.Arith.Place.eventually_le_one z)
  apply (Filter.eventually_cofinite.mp ((e x).and (e y))).subset
  rintro v h ⟨a,b⟩
  change log (localMax x y v) ≠ 0 at h
  change v.abv x ≤ 1 at a
  change v.abv y ≤ 1 at b
  exact h (by rw [localMax,max_eq_right (max_le a b),log_one])

lemma clear (x y : K) :
    ∃ a b d : 𝓞 K, (d:K) ≠ 0 ∧ (a:K)=d*x ∧ (b:K)=d*y := by
  obtain ⟨a,b,hb,e⟩ := IsFractionRing.div_surjective (𝓞 K) x
  obtain ⟨c,d,hd,f⟩ := IsFractionRing.div_surjective (𝓞 K) y
  have bn : (b:K) ≠ 0 := by exact_mod_cast nonZeroDivisors.ne_zero hb
  have dn : (d:K) ≠ 0 := by exact_mod_cast nonZeroDivisors.ne_zero hd
  refine ⟨a*d,c*b,b*d,?_,?_,?_⟩
  · exact mul_ne_zero bn dn
  · change (a:K)*d=(b:K)*d*x
    rw [← e]; change _ = _ * ((a:K)/b); field_simp
  · change (c:K)*b=(b:K)*d*y
    rw [← f]; change _ = _ * ((c:K)/d); field_simp

lemma clear_ideal {x y : K} {a b d : 𝓞 K} (ha : (a:K)=d*x) (hb : (b:K)=d*y) :
    ((Ideal.span (Set.range ![a,b,d])) : FI K) =
      spanSingleton (𝓞 K)⁰ (d:K) * (ideal x y).val := by
  have e : Set.range ![a,b,d] = {a,b,d} := by
    ext u
    simp [eq_comm,or_comm,or_left_comm]
  rw [e,Ideal.span_insert,Ideal.span_insert,coeIdeal_sup,coeIdeal_sup,
    coeIdeal_span_singleton,coeIdeal_span_singleton,coeIdeal_span_singleton]
  change spanSingleton _ (a:K) + (spanSingleton _ (b:K) + spanSingleton _ (d:K)) =
    _ * ((spanSingleton _ x ⊔ spanSingleton _ y) ⊔ 1)
  rw [ha,hb,sup_eq_add,sup_eq_add,mul_add,mul_add,spanSingleton_mul_spanSingleton,
    spanSingleton_mul_spanSingleton,mul_one,add_assoc]

lemma triple_sup (v : FinPlace K) {a b d : 𝓞 K} {x y : K}
    (ha : (a:K)=d*x) (hb : (b:K)=d*y) :
    (⨆ i, v.mathlib ((![a,b,d] i : 𝓞 K) : K)) =
      (v.abv d * localMax x y v) ^ v.deg := by
  let f : Fin 3 → ℝ := fun i => v.mathlib ((![a,b,d] i : 𝓞 K) : K)
  have h : (⨆ i, f i) = max (max (v.mathlib a) (v.mathlib b)) (v.mathlib d) := by
    refine le_antisymm (ciSup_le ?_) (max_le (max_le ?_ ?_) ?_)
    · intro i
      fin_cases i
      · exact le_max_of_le_left (le_max_left ..)
      · exact le_max_of_le_left (le_max_right ..)
      · exact le_max_right ..
    · exact le_ciSup (Finite.bddAbove_range f) 0
    · exact le_ciSup (Finite.bddAbove_range f) 1
    · exact le_ciSup (Finite.bddAbove_range f) 2
  have pm (u z : ℝ) (hu : 0 ≤ u) (hz : 0 ≤ z) :
      max (u^v.deg) (z^v.deg) = (max u z)^v.deg := by
    rcases le_total u z with l|l
    · rw [max_eq_right l,max_eq_right (pow_le_pow_left₀ hu l _)]
    · rw [max_eq_left l,max_eq_left (pow_le_pow_left₀ hz l _)]
  refine h.trans ?_
  rw [← v.abv_pow_deg,← v.abv_pow_deg,← v.abv_pow_deg,ha,hb,map_mul,map_mul,
    pm _ _ (by positivity) (by positivity),pm _ _ (by positivity) (by positivity),
    localMax,mul_max_of_nonneg _ _ (v.abv.nonneg _),
    mul_max_of_nonneg _ _ (v.abv.nonneg _),mul_one]

variable [Algebra.IsQuadraticExtension ℚ K]

theorem base_envelope (x y : K) :
    (∑ᶠ v : FinPlace K, v.place.weight * log (localMax x y v)) =
      -log (normI (ideal x y))/2 := by
  obtain ⟨a,b,d,hd,ha,hb⟩ := clear x y
  have nz : ![a,b,d] ≠ 0 := by
    intro e
    have : d = 0 := congrFun e 2
    simp [this] at hd
  let N : ℝ := ↑(|Algebra.norm ℚ (d:K)| : ℚ)
  have n0 : N ≠ 0 := by
    unfold N
    exact_mod_cast abs_ne_zero.mpr (Algebra.norm_ne_zero_iff.mpr hd)
  have norm : (Ideal.absNorm (Ideal.span (Set.range ![a,b,d])) : ℝ) =
      N * normI (ideal x y) := by
    have h := congrArg FractionalIdeal.absNorm (clear_ideal ha hb)
    rw [coeIdeal_absNorm,map_mul,FractionalIdeal.absNorm_span_singleton] at h
    unfold N normI
    exact_mod_cast h
  have h := absNorm_mul_finprod_finitePlace_eq_one nz
  let e : FinPlace K ≃ FinitePlace K := FinitePlace.equivHeightOneSpectrum.symm
  rw [norm,← finprod_comp_equiv e] at h
  have a1 (v : FinPlace K) : 0 < localMax x y v :=
    zero_lt_one.trans_le (le_max_right ..)
  have p1 (v : FinPlace K) :
      (⨆ i, e v ((![a,b,d] i : 𝓞 K) : K)) = v.mathlib d * localMax x y v ^ v.deg := by
    rw [show e v = v.mathlib from rfl, triple_sup v ha hb, mul_pow, v.abv_pow_deg]
  simp_rw [p1] at h
  have fs : Function.HasFiniteMulSupport (fun v : FinPlace K => v.mathlib d) := by
    apply (Filter.eventually_cofinite.mp (OAI.NumberTheory.Transcendence.Arith.Place.eventually_iff_fin.mp
      (OAI.NumberTheory.Transcendence.Arith.Place.eventually_one hd))).subset
    intro v h0 e0
    change v.abv d = 1 at e0
    exact h0 (show v.mathlib d = 1 by rw [← v.abv_pow_deg,e0,one_pow])
  have gs : Function.HasFiniteMulSupport (fun v : FinPlace K => localMax x y v ^ v.deg) := by
    apply (localMax_finite x y).subset
    intro v h0 he
    have l : log (localMax x y v) = 0 := he
    exact h0 (show localMax x y v ^ v.deg = 1 by
      have e1 := congrArg Real.exp l
      rw [Real.exp_log (a1 v),exp_zero] at e1
      rw [e1, one_pow])
  have d1 : (∏ᶠ v : FinPlace K, v.mathlib d) = N⁻¹ := by
    refine (finprod_comp_equiv e (f:=fun v : FinitePlace K => v (d:K))).trans ?_
    rw [FinitePlace.prod_eq_inv_abs_norm hd]
    simp [N]
  rw [finprod_mul_distrib fs gs,d1] at h
  have hm : normI (ideal x y) * (∏ᶠ v : FinPlace K, localMax x y v ^ v.deg) = 1 := by
    rw [← h]
    field_simp
  have z := congrArg log hm
  rw [log_one,log_mul (norm_pos _).ne' (right_ne_zero_of_mul (by rw [hm]; norm_num)),
      Real.log_finprod (fun v => pow_pos (a1 v) v.deg)] at z
  have zz (v : FinPlace K) : log (localMax x y v ^ v.deg) =
      2 * (v.place.weight * log (localMax x y v)) := by
    rw [log_pow,OAI.NumberTheory.Transcendence.Arith.Place.weight,
      Algebra.IsQuadraticExtension.finrank_eq_two]
    change _ = 2 * ((v.deg:ℝ) / ↑(2:ℕ) * _)
    push_cast
    ring
  simp_rw [zz] at z
  rw [← mul_finsum] at z
  linarith


variable {x y : K} {p : ℕ} (t : Triple p x y)
omit [Algebra.IsQuadraticExtension ℚ K] in
lemma Triple.max_pair (hp : 0 < p) (v : FinPlace K) :
    max (v.abv t.a) (v.abv t.b) = localMax x y v := by
  let M := max (v.abv t.a) (v.abv t.b)
  have e : t.c^p = -(t.a^p+t.b^p) := by linear_combination t.eq
  have hc : v.abv t.c ≤ M := by
    by_contra! bad
    have h := pow_lt_pow_left₀ bad ((v.abv.nonneg _).trans (le_max_left ..)) hp.ne'
    rw [← map_pow,e,map_neg_eq_map] at h
    refine h.not_ge ((v.isNonarchimedean ..).trans (max_le ?_ ?_))
    · rw [map_pow]
      exact pow_le_pow_left₀ (v.abv.nonneg _) (le_max_left ..) p
    · rw [map_pow]
      exact pow_le_pow_left₀ (v.abv.nonneg _) (le_max_right ..) p
  have f (a : K) (h : a ∈ [x,y,-1]) : v.abv a ≤ M := by
    have z := t.perm.mem_iff.mpr h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at z
    rcases z with rfl | rfl | rfl
    · exact le_max_left ..
    · exact le_max_right ..
    · exact hc
  have g (a : K) (h : a ∈ [t.a,t.b,t.c]) : v.abv a ≤ localMax x y v := by
    have z := t.perm.mem_iff.mp h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at z
    rcases z with rfl | rfl | rfl
    · exact le_max_of_le_left (le_max_left ..)
    · exact le_max_of_le_left (le_max_right ..)
    · rw [map_neg_eq_map,map_one]
      exact le_max_right ..
  refine le_antisymm (max_le (g _ (by simp)) (g _ (by simp))) ?_
  refine max_le (max_le (f _ (by simp)) (f _ (by simp))) ?_
  simpa only [map_neg_eq_map,map_one] using f (-1) (by simp)

variable {E : Type} [Field E] [NumberField E] {t : Triple p x y}

theorem CoverPoint.ideal_formula (q : CoverPoint E t) (hp : 0 < p) : q.IdealFormula := by
  let F : OAI.NumberTheory.Transcendence.Arith.Place K → ℝ
    | .inf _ => 0
    | .fin v => log (localMax x y v)
  have hf : Function.HasFiniteSupport F := by
    refine Filter.eventually_cofinite.mp (show ∀ᶠ v in Filter.cofinite, F v = 0 from ?_)
    exact OAI.NumberTheory.Transcendence.Arith.Place.eventually_iff_fin.mpr
      (Filter.eventually_cofinite.mpr (localMax_finite x y))
  have h := OAI.NumberTheory.Transcendence.Arith.Place.weighted_comap q.ι hf
  have a : Function.HasFiniteSupport (fun w : OAI.NumberTheory.Transcendence.Arith.Place E =>
      w.weight * F (w.comap q.ι)) :=
    Function.HasFiniteSupport.mul_right OAI.NumberTheory.Transcendence.Arith.Place.weight
      (OAI.NumberTheory.Transcendence.Arith.Place.hasFiniteSupport_comap q.ι hf)
  have b : Function.HasFiniteSupport (fun w : OAI.NumberTheory.Transcendence.Arith.Place K =>
      w.weight * F w) :=
    Function.HasFiniteSupport.mul_right OAI.NumberTheory.Transcendence.Arith.Place.weight hf
  rw [OAI.NumberTheory.Transcendence.Arith.Place.finsum_split a,
    OAI.NumberTheory.Transcendence.Arith.Place.finsum_split b] at h
  simp only [F,OAI.NumberTheory.Transcendence.Arith.Place.comap_inf,
    OAI.NumberTheory.Transcendence.Arith.Place.comap_fin,mul_zero,Finset.sum_const_zero,zero_add] at h
  unfold IdealFormula
  refine Eq.trans ?_ (h.trans (base_envelope x y))
  apply finsum_congr
  intro v
  rw [envelope,← t.max_pair hp,FinPlace.abv_comap,FinPlace.abv_comap]
  rcases le_total (v.abv (q.ι t.a)) (v.abv (q.ι t.b)) with l|l
  · rw [max_eq_right l,max_eq_right
      (log_le_log (v.abv.pos ((map_ne_zero q.ι).mpr t.na)) l)]
  · rw [max_eq_left l,max_eq_left
      (log_le_log (v.abv.pos ((map_ne_zero q.ι).mpr t.nb)) l)]

end QuadraticFermat.Arithmetic
