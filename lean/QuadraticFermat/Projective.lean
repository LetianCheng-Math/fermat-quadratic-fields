import QuadraticFermat.Archimedean

noncomputable section
open Real NumberField QuadraticFermat.Local
open OAI.NumberTheory.Beal.Spectral
open OAI.NumberTheory.Transcendence.Arith hiding Emb
open scoped BigOperators
namespace QuadraticFermat.Arithmetic
variable {K : Type*} [Field K] [NumberField K] {x y : K} {p n : ℕ}
variable {E : Type} [Field E] [NumberField E]
namespace CoverPoint
variable {t : Triple p x y} (q : CoverPoint E t)

def height (z : Fin 2 → E) :=
  (𝔼 σ : E →+* ℂ, archLog (fun i => σ (z i))) -
    ∑ᶠ v : FinPlace E, v.place.weight * delta v z

lemma span_pos {z : Fin 2 → E} (hz : z ≠ 0) (v : FinPlace E) : 0 < spanSize v z := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hz
  have a := v.abv.pos (show z i ≠ 0 from hi)
  fin_cases i
  · exact lt_of_lt_of_le a (le_max_left ..)
  · exact lt_of_lt_of_le a (le_max_right ..)

lemma finite_part {z : Fin 2 → E} (hz : z ≠ 0) :
    Function.HasFiniteSupport (fun v : FinPlace E => v.place.weight * delta v z) := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hz
  have eq := OAI.NumberTheory.Transcendence.Arith.Place.eventually_iff_fin.mp
    (OAI.NumberTheory.Transcendence.Arith.Place.eventually_one (show z i ≠ 0 from hi))
  have le (j : Fin 2) := OAI.NumberTheory.Transcendence.Arith.Place.eventually_iff_fin.mp
    (OAI.NumberTheory.Transcendence.Arith.Place.eventually_le_one (z j))
  apply (Filter.eventually_cofinite.mp ((eq.and (le 0)).and (le 1))).subset
  rintro v hv ⟨⟨a,b⟩,c⟩
  have e : v.abv (z i)=1 := a
  have m : max (v.abv (z 0)) (v.abv (z 1)) = 1 := by
    refine le_antisymm (max_le b c) ?_
    rw [← e]
    fin_cases i
    · exact le_max_left ..
    · exact le_max_right ..
  exact hv (by simp [delta,m])

omit [NumberField E] in
lemma length_pos {z : Fin 2 → E} (hz : z ≠ 0) (σ : E →+* ℂ) :
    0 < sqLength (fun i => σ (z i)) := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hz
  have a := norm_pos_iff.mpr ((map_ne_zero σ).mpr (show z i ≠ 0 from hi))
  unfold sqLength
  fin_cases i <;> simp only [Fin.isValue,Fin.zero_eta] at a <;> positivity

theorem height_scale {z : Fin 2 → E} (hz : z ≠ 0) {d : E} (hd : d ≠ 0) :
    height (fun i => d * z i) = height z := by
  have ar (σ : E →+* ℂ) : archLog (fun i => σ (d*z i)) =
      archLog (fun i => σ (z i)) + log ‖σ d‖ := by
    simp only [map_mul,archLog]
    rw [sq_scale (fun i => σ (z i)) (σ d),
      log_mul (pow_ne_zero _ (norm_ne_zero_iff.mpr ((map_ne_zero σ).mpr hd)))
        (length_pos hz σ).ne',log_pow]
    push_cast; ring
  have loc (v : FinPlace E) : v.place.weight * delta v (fun i => d*z i) =
      v.place.weight * delta v z - v.place.weight * log (v.abv d) := by
    have e : max (v.abv (d*z 0)) (v.abv (d*z 1)) = v.abv d * spanSize v z := by
      rw [map_mul,map_mul,spanSize,mul_max_of_nonneg _ _ (v.abv.nonneg d)]
    unfold delta
    rw [e,log_mul (v.abv.pos hd).ne' (span_pos hz _).ne',spanSize]; ring
  unfold height
  simp_rw [ar,loc]
  rw [Finset.expect_add_distrib,finsum_sub_distrib (finite_part hz) (finite_log d),
    product_formula]
  ring

lemma finite_size (v : FinPlace E) :
    spanSize v q.row ^ 6 ≤ max 1 (v.abv (q.r^2)) := by
  have one : v.abv q.w = 1 := by
    apply (pow_left_inj₀ (v.abv.nonneg _) zero_le_one (by decide : 3 ≠ 0)).mp
    rw [← map_pow,Cover.cube q.omega,map_one,one_pow]
  have b : spanSize v q.row ≤ max (v.abv q.u) (v.abv q.v) := by
    apply max_le
    · change v.abv (q.u-q.v) ≤ _
      rw [sub_eq_add_neg]
      exact (v.isNonarchimedean ..).trans (by rw [map_neg_eq_map])
    · change v.abv (q.w*q.u-q.w^2*q.v) ≤ _
      rw [sub_eq_add_neg]
      exact (v.isNonarchimedean ..).trans
        (by rw [map_neg_eq_map,map_mul,map_mul,map_pow,one,one_pow,one_mul,one_mul])
  have h : spanSize v q.row ^ 3 ≤ max 1 (v.abv q.r) := by
    refine (pow_le_pow_left₀ ((v.abv.nonneg _).trans (le_max_left ..)) b 3).trans ?_
    rcases le_total (v.abv q.u) (v.abv q.v) with c|c
    · rw [max_eq_right c,← map_pow,q.right]
      exact (v.isNonarchimedean ..).trans (by rw [map_one])
    rw [max_eq_left c,← map_pow,q.left,sub_eq_add_neg]
    exact (v.isNonarchimedean ..).trans (by rw [map_one,map_neg_eq_map])
  have nn : 0 ≤ spanSize v q.row := (v.abv.nonneg _).trans (le_max_left ..)
  rw [show 6=3*2 by decide,pow_mul,map_pow]
  refine (pow_le_pow_left₀ (pow_nonneg nn _) h 2).trans ?_
  rcases le_total 1 (v.abv q.r) with l|l
  · rw [max_eq_right l]; exact le_max_right ..
  rw [max_eq_left l,one_pow]; exact le_max_left ..

omit [NumberField E] in
lemma r_ne : q.r ≠ 0 := by
  intro e
  have h := q.square
  rw [e,zero_pow (by decide)] at h
  exact ((map_ne_zero q.ι).mpr (neg_ne_zero.mpr (pow_ne_zero _ (div_ne_zero t.na t.nb)))) h.symm


lemma row_ne : q.row ≠ 0 := by
  intro e
  have a : q.u-q.v=0 := congrFun e 0
  have h := q.left
  rw [sub_eq_zero.mp a,q.right] at h
  exact q.r_ne (by linear_combination h/2)

def flow (j : Bool) (v : FinPlace E) :=
  v.place.weight * max (if j then log (v.abv (q.r^2)) else -log (v.abv (q.r^2))) 0

lemma flow_finite (j : Bool) : Function.HasFiniteSupport (q.flow j) := by
  apply (finite_log (q.r^2)).subset
  intro v h e
  have eq : log (v.abv (q.r^2)) = 0 := (mul_eq_zero.mp e).resolve_left v.place.weight_pos.ne'
  exact h (by rw [flow,eq];simp)

theorem lower_finite : height q.row - q.average ≤ (∑ᶠ v, q.flow true v)/6 := by
  have h : ∀ v, 6 * -(v.place.weight * delta v q.row) ≤ q.flow true v := by
    intro v
    have e := Real.log_le_log (pow_pos (span_pos q.row_ne v) 6) (q.finite_size v)
    rw [log_pow] at e
    have r : log (max 1 (v.abv (q.r^2))) ≤ max (log (v.abv (q.r^2))) 0 := by
      rcases le_total 1 (v.abv (q.r^2)) with l|l
      · rw [max_eq_right l]; exact le_max_left ..
      rw [max_eq_left l,log_one]; exact le_max_right ..
    push_cast at e
    change 6 * -(v.place.weight * -log (spanSize v q.row)) ≤
      v.place.weight * max (log (v.abv (q.r^2))) 0
    linarith only [mul_le_mul_of_nonneg_left (e.trans r) v.place.weight_pos.le]
  have total := finsum_le_finsum
    (Function.HasFiniteSupport.mul_right (fun _ => (6:ℝ)) (finite_part q.row_ne).neg)
    (q.flow_finite true) h
  change (∑ᶠ v : FinPlace E, 6 * -(v.place.weight * delta v q.row)) ≤ _ at total
  rw [← mul_finsum, finsum_neg_distrib] at total
  unfold height average
  linarith only [total]

variable {f : Fin n → Fibre K p}
def compatible (s : Local.Sequence E f) :=
  ∀ k, ∃ d : E, d ≠ 0 ∧ ∀ i, ((s.rows k).A 0 i:E) = d * q.row i

def family (s : Local.Sequence E f) (h : q.compatible s) : Family E f (height q.row) where
  toSequence := s
  height := by
    intro k
    obtain ⟨d,hd,e⟩ := h k
    change height (fun i => ((s.rows k).A 0 i:E)) = _
    rw [funext e]
    exact height_scale q.row_ne hd

variable [Algebra.IsQuadraticExtension ℚ K]

theorem flow_sum (s : Local.Sequence E f)
    (matchVal : ∀ i, (s.places i).abv (q.r^2) = ‖(f i).σ (f i).z‖)
    (off : ∀ v, v ∉ Set.range s.places → v.abv (q.r^2) = 1)
    (j : Bool) :
    (∑ᶠ v, q.flow j v) = ∑ i, (f i).site.μ *
      (if j then (f i).site.C else (f i).site.B) := by
  have supp : Function.support (q.flow j) ⊆
      (Finset.univ.map s.places : Finset (FinPlace E)) := by
    intro v h
    by_contra bad
    have hv : v ∉ Set.range s.places := by
      rintro ⟨i,rfl⟩
      exact bad (Finset.mem_map.mpr ⟨i,Finset.mem_univ _,rfl⟩)
    exact h (by rw [flow,off v hv];simp)
  rw [finsum_eq_sum_of_support_subset _ supp,Finset.sum_map]
  apply Finset.sum_congr rfl
  intro i _
  have hpos : 0 < log (f i).p := (f i).site.log_pos
  change _ = (f i).μ * _
  rw [flow,matchVal,← s.mass i,(f i).masses.1,(f i).masses.2,mul_assoc]
  unfold Fibre.a
  cases j <;> simp [mul_max_of_nonneg _ _ hpos.le,mul_div_cancel₀ _ hpos.ne']
end CoverPoint
end QuadraticFermat.Arithmetic
