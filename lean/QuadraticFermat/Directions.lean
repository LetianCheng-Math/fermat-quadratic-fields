import QuadraticFermat.Product

noncomputable section
open Real Filter NumberField
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Spectral OAI.NumberTheory.Transcendence.Arith
open scoped Matrix
namespace QuadraticFermat.Local
variable {K : Type*} [Field K] {p n : ℕ}
variable {E : Type} [Field E] [NumberField E]

lemma no_direction {L : Type*} [Field L] [CharZero L] {w U : L} (hw : w^2+w+1=0)
    (lo : 1-U^3 ≠ 0) (hi : 1+U^3 ≠ 0) (a : Fin 6) :
    dirDet a (1-U) (w-w^2*U) ≠ 0 := by
  let x := Cover.s U
  let y := Cover.t w U
  let z := Cover.u w U
  have p : x*y*z ≠ 0 := by rw [show x*y*z=1-U^3 from Cover.product hw U]; exact lo
  have d : ((x-y)*(y-z)*(z-x))^2 ≠ 0 := by
    rw [show ((x-y)*(y-z)*(z-x))^2 = -27*(1+U^3)^2 from Cover.discriminant hw U]
    exact mul_ne_zero (by norm_num) (pow_ne_zero 2 hi)
  have e : x+y+z=0 := Cover.zero_sum hw U
  change dirDet a x y ≠ 0
  intro h
  fin_cases a <;> norm_num [dirDet,Basis.flag,Basis.base,Basis.rot,sub_eq_zero] at h
  · apply p; rw [h]; ring
  · apply p; rw [h]; ring
  · apply p; rw [show z=0 by linear_combination e-h]; ring
  · apply d; rw [show z=y by linear_combination e-h]; ring
  · apply d; rw [show z=x by linear_combination e+h]; ring
  · apply d; rw [show x=y by linear_combination h]; ring

def Avoids (t : AtPrime) (a : Fin 6) := dirDet a (t.z 0) (t.z 1) ≠ 0

lemma Fibre.avoids (t : Fibre K p) (a : Fin 6) :
    dirDet a (1-t.U) (t.w-t.w^2*t.U) ≠ 0 := by
  have hr : t.r ≠ 0 := by
    intro e
    apply t.value.ne
    exact t.square.symm.trans (by simp [e])
  have hn : 1-t.r ≠ 0 := by
    intro h
    have h1 := sub_eq_zero.mp h
    have e : t.σ (1-t.z) = 0 := by
      rw [map_sub,map_one,show t.σ t.z = t.r^2 from t.square.symm,← h1,one_pow,sub_self]
    rw [t.complement] at e
    exact ((map_ne_zero _).mpr (pow_ne_zero _ (inv_ne_zero t.hy))) e
  apply no_direction t.omega
  · rw [t.cube,show 1-(1+t.r)/(1-t.r) = -2*t.r/(1-t.r) by field_simp; ring]
    exact div_ne_zero (mul_ne_zero (by norm_num) hr) hn
  · rw [t.cube,show 1+(1+t.r)/(1-t.r) = 2/(1-t.r) by field_simp; ring]
    exact div_ne_zero (by norm_num) hn

lemma matches_avoids {t : Fibre K p} {v : FinPlace E} {x : Fin 2 → 𝓞 E}
    (h : Matches t v x) (a : Fin 6) : dirDet a (x 0:E) (x 1:E) ≠ 0 := by
  obtain ⟨u,hu,e⟩ := h
  have i : Avoids (imageRow v x) a := by
    rw [e]
    change dirDet a (u*_) (u*_) ≠ 0
    rw [show dirDet a (u*(1-t.U)) (u*(t.w-t.w^2*t.U)) =
      u * dirDet a (1-t.U) (t.w-t.w^2*t.U) by unfold dirDet; ring]
    exact mul_ne_zero hu (t.avoids a)
  intro eq
  apply i
  change dirDet a (v.embedding (x 0:E)) (v.embedding (x 1:E)) = 0
  simpa only [dirDet,map_sub,map_mul,map_zero,map_intCast] using congrArg v.embedding eq

variable [Algebra ℚ K] [Algebra.IsQuadraticExtension ℚ K]
namespace Family
variable {f : Fin n → Fibre K p} {H : ℝ} (g : Family E f H)

include g in
theorem product (hn : 0 < n) (s : ∀ i, (f i).site.Choice) (a : Fin 6) :
    ∃ l : Fin n → ℝ, (∀ i, 0 ≤ l i) ∧
      (∀ i, (s i).i = a → (f i).site.c ≤ l i) ∧
      (∑ i, (f i).site.μ*l i) ≤ H + charge (tag a) := by
  let x := (g.rows 0).A 0
  have neq : dirDet a (x 0:E) (x 1:E) ≠ 0 := matches_avoids (g.matchRow 0 ⟨0,hn⟩) a
  refine ⟨fun i => defect a x (g.places i) / log (f i).p,
    fun i => div_nonneg (defect_pos neq _) (f i).site.log_pos.le,?_,?_⟩
  · intro i hi
    obtain ⟨w,hw,_⟩ := ((f i).site.row (s i)).chooseWeight
    let F := (f i).site.flag (s i) w hw
    have fit : F.Fits (g.places i) (fun j => (x j:E)) := by
      apply fits_of_embedding
      change (imageRow (g.places i) x).fits F
      obtain ⟨u,hu,e⟩ := g.matchRow 0 i
      rw [show imageRow (g.places i) x = _ from e]
      exact (f i).fits (s i) hw u hu
    have e : F.cross (fun j => (x j:E)) = dirDet a (x 0:E) (x 1:E) := by
      change ((s i).basis.u:E)*_ - (s i).basis.v*_ = _
      rw [(s i).sameU,(s i).sameV,hi]
      rfl
    have l := slope_height _ F _ fit (by rwa [e])
    rw [e] at l
    exact (le_div_iff₀ (f i).site.log_pos).mpr l
  · have l := determinant_sum g.places a x (g.rows 0).nonzero neq
    rw [show archPart x - rowDelta x = H from g.height 0] at l
    refine le_trans (le_of_eq (Finset.sum_congr rfl ?_)) l
    intro i _
    change (f i).μ * _ = _
    rw [← g.mass i,mul_assoc,mul_div_cancel₀ _ (show log (f i).p ≠ 0 from (f i).site.log_pos.ne')]
end Family
end QuadraticFermat.Local
