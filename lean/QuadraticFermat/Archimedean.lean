import QuadraticFermat.Mark
import QuadraticFermat.Discriminant

noncomputable section
open Real NumberField QuadraticFermat.Local
open OAI.NumberTheory.Beal.Spectral
open OAI.NumberTheory.Transcendence.Arith hiding Emb
open scoped BigOperators ComplexConjugate
namespace QuadraticFermat.Arithmetic

private lemma mass_identity {w : ℂ} (hw : w^2+w+1=0) (a b : ℂ) :
    ‖a-b‖^2 + ‖a-w*b‖^2 + ‖a-w^2*b‖^2 = 3*(‖a‖^2+‖b‖^2) := by
  have hw1 : ‖w‖ = 1 := by
    have e := congrArg norm (Cover.cube hw)
    rw [norm_pow,norm_one] at e
    exact (pow_left_inj₀ (norm_nonneg w) zero_le_one (by decide : 3 ≠ 0)).mp
      (by rw [one_pow,e])
  have h : ‖w*b‖^2 = ‖b‖^2 := by rw [norm_mul,hw1,one_mul]
  have k : ‖w^2*b‖^2 = ‖b‖^2 := by rw [norm_mul,norm_pow,hw1,one_pow,one_mul]
  have f (x : ℂ) : ((‖a-x‖^2 : ℝ):ℂ) =
      ↑(‖a‖^2:ℝ)+↑(‖x‖^2:ℝ) - conj a*x - conj x*a := by
    push_cast
    rw [← Complex.conj_mul',← Complex.conj_mul',← Complex.conj_mul',map_sub]
    ring
  have e : b+w*b+w^2*b=0 := by linear_combination b*hw
  have ec := congrArg (starRingEnd ℂ) e
  rw [map_add,map_add,map_zero] at ec
  apply Complex.ofReal_injective
  rw [Complex.ofReal_add,Complex.ofReal_add,f,f,f,h,k,Complex.ofReal_mul,Complex.ofReal_add]
  norm_num only [Complex.ofReal_ofNat]
  linear_combination -conj a*e - a*ec

lemma cover_metric {w : ℂ} (hw : w^2+w+1=0) (a b : ℂ) :
    sqLength ![a-b,w*a-w^2*b] = √3 * (‖a‖^2+‖b‖^2) := by
  have hn : ‖w‖ = 1 := by
    apply (pow_left_inj₀ (norm_nonneg _) zero_le_one (by decide : 3 ≠ 0)).mp
    rw [← norm_pow,Cover.cube hw,norm_one,one_pow]
  have e : a-b+(w*a-w^2*b) = -(w^2*(a-w^2*b)) := by
    linear_combination (a-b*w^2+b*w-b)*hw
  simp only [sqLength,Matrix.cons_val_zero,Matrix.cons_val_one]
  rw [e,norm_neg,show w*a-w^2*b=w*(a-w*b) by ring,norm_mul,norm_mul,norm_pow,hn,
    one_mul,one_pow,one_mul,mass_identity hw,div_eq_iff (by positivity)]
  linear_combination -(‖a‖^2+‖b‖^2) * Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)

variable {K : Type*} [Field K] [NumberField K] {x y : K} {p : ℕ}
variable {E : Type} [Field E] [NumberField E]

structure CoverPoint (E : Type) [Field E] (t : Triple p x y) where
  ι : K →+* E
  r : E
  w : E
  u : E
  v : E
  omega : w^2+w+1=0
  square : r^2 = ι (-(t.a/t.b)^p)
  left : u^3 = 1-r
  right : v^3 = 1+r

namespace CoverPoint
variable {t : Triple p x y} (q : CoverPoint E t)
def row : Fin 2 → E := ![q.u-q.v,q.w*q.u-q.w^2*q.v]

lemma length (τ : E →+* ℂ) : sqLength (fun i => τ (q.row i)) =
    √3 * (‖τ q.u‖^2 + ‖τ q.v‖^2) := by
  have h : (τ q.w)^2+τ q.w+1=0 := by simpa using congrArg τ q.omega
  have e : (fun i => τ (q.row i)) = ![τ q.u-τ q.v, τ q.w*τ q.u-τ q.w^2*τ q.v] := by
    funext i; fin_cases i <;> simp [row]
  rw [e,cover_metric h]

lemma cubic (τ : E →+* ℂ) :
    (‖τ q.u‖^2)^3 + (‖τ q.v‖^2)^3 = 2*(1+‖τ q.r‖^2) := by
  rw [← pow_mul,← pow_mul,show 2*3=3*2 by decide,pow_mul,pow_mul,
    ← norm_pow _ 3,← norm_pow _ 3,← map_pow _ _ 3,← map_pow _ _ 3,q.left,q.right,map_add,map_sub,map_one]
  have h := parallelogram_law_with_norm ℂ (1:ℂ) (τ q.r)
  rw [norm_one] at h
  linarith

def arch (σ : K →ₐ[ℚ] ℂ) (τ : E →+* ℂ) (he : τ.comp q.ι = σ.toRingHom) :
    Arch p where
  R := radius x y σ
  B := ‖σ t.a‖^p
  C := ‖σ t.b‖^p
  u := ‖τ q.u‖^2
  v := ‖τ q.v‖^2
  W := sqLength (fun i => τ (q.row i))
  rpos := zero_lt_one.trans_le (rad_one ..)
  cpos := pow_pos (norm_pos_iff.mpr ((map_ne_zero _).mpr t.nb)) _
  upos := sq_nonneg _
  vpos := sq_nonneg _
  wpos := by
    rw [q.length]
    apply mul_pos (by positivity)
    have h := q.cubic τ
    by_contra! bad
    have a : ‖τ q.u‖^2 = 0 := by nlinarith [sq_nonneg ‖τ q.v‖]
    have b : ‖τ q.v‖^2 = 0 := by nlinarith [sq_nonneg ‖τ q.u‖]
    rw [a,b] at h; nlinarith
  maxB := pow_le_pow_left₀ (norm_nonneg _)
    (by rw [t.rad]; exact le_max_of_le_left (le_max_left ..)) _
  maxC := pow_le_pow_left₀ (norm_nonneg _)
    (by rw [t.rad]; exact le_max_of_le_left (le_max_right ..)) _
  cube := by
    have f : ‖τ q.r‖^2 = ‖σ t.a‖^p/‖σ t.b‖^p := by
      rw [← norm_pow,← map_pow,q.square,← RingHom.comp_apply,he]
      simp [norm_pow,div_pow]
    rw [q.cubic,f]
    have n := norm_pos_iff.mpr ((map_ne_zero σ).mpr t.nb)
    field_simp
  metric := q.length τ

def average := 𝔼 τ : E →+* ℂ, archLog (fun i => τ (q.row i))

theorem maxAbove (σ : K →+* ℂ) :
    ∃ τ : E →+* ℂ, τ.comp q.ι = σ ∧ ∀ τ' : E →+* ℂ, τ'.comp q.ι = σ →
      archLog (fun i => τ' (q.row i)) ≤ archLog (fun i => τ (q.row i)) := by
  classical
  obtain ⟨τ,hτ⟩ := OAI.NumberTheory.Transcendence.Arith.Emb.exists_comp_eq q.ι σ
  let S := Finset.univ.filter (fun ρ : E →+* ℂ => ρ.comp q.ι = σ)
  have hn : S.Nonempty := ⟨τ,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hτ⟩⟩
  obtain ⟨z,hz,h⟩ := Finset.exists_max_image S
    (fun ρ => archLog (fun i => ρ (q.row i))) hn
  exact ⟨z,(Finset.mem_filter.mp hz).2,fun ρ he =>
    h ρ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,he⟩)⟩

theorem two_arch (σ : Emb K) :
    ∃ a b : Arch p, a.R = radius x y (σ 0) ∧ b.R = radius x y (σ 1) ∧
      a.C = ‖σ 0 t.b‖^p ∧ b.C = ‖σ 1 t.b‖^p ∧ q.average ≤ (log a.W + log b.W)/4 := by
  choose τ he hmax using q.maxAbove
  let B (η : K →+* ℂ) := archLog (fun i => τ η (q.row i))
  have h : q.average ≤ 𝔼 η : K →+* ℂ, B η := by
    rw [← OAI.NumberTheory.Transcendence.Arith.Emb.expect_comp q.ι B]
    exact Finset.expect_le_expect (fun ρ _ => hmax (ρ.comp q.ι) ρ rfl)
  let e := σ.trans (RingHom.equivRatAlgHom K ℂ).symm
  rw [Finset.expect_eq_sum_div_card,Finset.card_univ,← Fintype.card_congr e,
    Fintype.card_fin,← Equiv.sum_comp e,Fin.sum_univ_two] at h
  refine ⟨q.arch (σ 0) _ (he _),q.arch (σ 1) _ (he _),rfl,rfl,rfl,rfl,?_⟩
  change q.average ≤ (log (sqLength (fun i => τ (e 0) (q.row i))) +
    log (sqLength (fun i => τ (e 1) (q.row i))))/4
  unfold B archLog at h
  push_cast at h
  linarith

theorem lift (σ : Emb K) {H : ℝ} (finite : H - q.average ≤ p*Triple.coord σ x y t.b/6) :
    Nonempty (Lift p (ht σ x y) H) := by
  obtain ⟨a,b,ra,rb,ca,cb,w⟩ := q.two_arch σ
  refine ⟨⟨a,b,log (normI (ideal x y)),?_,?_⟩⟩
  · have h0 := zero_lt_one.trans_le (rad_one x y (σ 0))
    have h1 := zero_lt_one.trans_le (rad_one x y (σ 1))
    rw [ra,rb,ht,mul_div_cancel₀ _ (by norm_num),log_div (by positivity)
      (norm_pos (ideal x y)).ne',log_mul h0.ne' h1.ne']
  · rw [ca,cb,log_pow,log_pow]
    unfold Triple.coord at finite
    linarith

end CoverPoint
end QuadraticFermat.Arithmetic
