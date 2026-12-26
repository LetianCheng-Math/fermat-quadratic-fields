import QuadraticFermat.Projective

noncomputable section
open Real NumberField QuadraticFermat.Local
open OAI.NumberTheory.Transcendence.Arith hiding Emb
open scoped BigOperators
namespace QuadraticFermat.Arithmetic.CoverPoint
variable {K : Type*} [Field K] [NumberField K] {x y : K} {p : ℕ}
variable {E : Type} [Field E] [NumberField E] {t : Triple p x y} (q : CoverPoint E t)

/-- The common finite norm of the two coordinates in the extension.
The fractional ideal norm identity is proved in Envelope.lean. -/
def envelope (v : FinPlace E) := v.place.weight *
    max (log (v.abv (q.ι t.a))) (log (v.abv (q.ι t.b)))

def IdealFormula := (∑ᶠ v, q.envelope v) = -log (normI (ideal x y))/2

lemma envelope_finite : Function.HasFiniteSupport q.envelope := by
  apply ((finite_log (q.ι t.a)).union (finite_log (q.ι t.b))).subset
  intro v h
  by_contra bad
  have a := (mul_eq_zero.mp (show v.place.weight*log (v.abv (q.ι t.a)) = 0
    from not_ne_iff.mp (fun he => bad (.inl he)))).resolve_left v.place.weight_pos.ne'
  have b := (mul_eq_zero.mp (show v.place.weight*log (v.abv (q.ι t.b)) = 0
    from not_ne_iff.mp (fun he => bad (.inr he)))).resolve_left v.place.weight_pos.ne'
  exact h (by rw [envelope,a,b,max_self,mul_zero])

lemma coord_formula (σ : Emb K) (u : K) :
    (∑ᶠ v : FinPlace E, v.place.weight * log (v.abv (q.ι u))) =
      -(log ‖σ 0 u‖ + log ‖σ 1 u‖)/2 := by
  let e := σ.trans (RingHom.equivRatAlgHom K ℂ).symm
  have ex := OAI.NumberTheory.Transcendence.Arith.Emb.expect_comp q.ι
    (fun η : K →+* ℂ => log ‖η u‖)
  rw [product_formula,neg_div]
  congr 1
  refine ex.trans ?_
  rw [Finset.expect_eq_sum_div_card,Finset.card_univ,← Fintype.card_congr e,
    Fintype.card_fin,← Equiv.sum_comp e,Fin.sum_univ_two]
  norm_num [e]

lemma one_flow (j : Bool) (v : FinPlace E) :
    q.flow j v = (p:ℝ) * (q.envelope v -
      v.place.weight * log (v.abv (q.ι (if j then t.b else t.a)))) := by
  have h : log (v.abv (q.r^2)) =
      p * (log (v.abv (q.ι t.a)) - log (v.abv (q.ι t.b))) := by
    rw [q.square,map_neg,map_neg_eq_map,map_pow,map_pow,map_div₀,map_div₀,
      log_pow,log_div (v.abv.pos ((map_ne_zero q.ι).mpr t.na)).ne'
        (v.abv.pos ((map_ne_zero q.ι).mpr t.nb)).ne']
  rw [flow,h,envelope]
  rcases le_total (log (v.abv (q.ι t.a))) (log (v.abv (q.ι t.b))) with l|l
  · have ql := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (α:=ℝ) p) (sub_nonpos.mpr l)
    cases j <;> simp only [Bool.false_eq_true,ite_false,ite_true,max_eq_right l,
      max_eq_right ql,max_eq_left (neg_nonneg.mpr ql)] <;> ring
  · have ql := mul_nonneg (Nat.cast_nonneg (α:=ℝ) p) (sub_nonneg.mpr l)
    cases j <;> simp only [Bool.false_eq_true,ite_false,ite_true,max_eq_left l,
      max_eq_left ql,max_eq_right (neg_nonpos.mpr ql)] <;> ring

theorem balance (σ : Emb K) (formula : q.IdealFormula) (j : Bool) :
    (∑ᶠ v, q.flow j v) = p*Triple.coord σ x y (if j then t.b else t.a) := by
  unfold IdealFormula at formula
  simp_rw [q.one_flow]
  rw [← mul_finsum,finsum_sub_distrib q.envelope_finite (finite_log _),formula,q.coord_formula σ]
  unfold Triple.coord
  ring
end QuadraticFermat.Arithmetic.CoverPoint
