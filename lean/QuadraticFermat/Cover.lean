import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Analysis.Complex.Basic

namespace QuadraticFermat.Cover

variable {F : Type*} [Field F]

def s (U : F) := 1-U
def t (w U : F) := w-w^2*U
def u (w U : F) := w^2-w*U
def Δ (x y z : F) := (x-y)*(y-z)*(z-x)
noncomputable def Φ (x y z : F) := 27*(x*y*z)^2/(Δ x y z)^2

lemma cube {w : F} (hw : w^2+w+1=0) : w^3 = 1 := by
  linear_combination (w-1)*hw

lemma norm_factor {w : F} (hw : w^2+w+1=0) (a : F) :
    (1-a)*(1-w*a)*(1-w^2*a) = 1-a^3 := by
  linear_combination (1-a)*(a^2 * (cube hw) - a*hw)

lemma zero_sum {w : F} (hw : w^2+w+1=0) (U : F) :
    s U + t w U + u w U = 0 := by
  unfold s t u
  linear_combination (1-U)*hw

lemma product {w : F} (hw : w^2+w+1=0) (U : F) :
    s U * t w U * u w U = 1-U^3 := by
  have h : u w U = w^2*(1-w^2*U) := by
    unfold u
    linear_combination w*U*(cube hw)
  rw [h, show t w U = w*(1-w*U) by unfold t; ring]
  calc
    _ = w^3*((1-U)*(1-w*U)*(1-w^2*U)) := by unfold s; ring
    _ = _ := by rw [cube hw,norm_factor hw,one_mul]

lemma discriminant {w : F} (hw : w^2+w+1=0) (U : F) :
    (Δ (s U) (t w U) (u w U))^2 = -27*(1+U^3)^2 := by
  have a : s U - t w U = (1-w)*(1-w^2*(-U)) := by
    unfold s t
    linear_combination U*(cube hw)
  have b : t w U - u w U = (w-w^2)*(1-(-U)) := by unfold t u; ring
  have c : u w U - s U = (w^2-1)*(1-w*(-U)) := by
    unfold s u
    linear_combination -U*(cube hw)
  have f : (1-w)*(w^2-1) = -3 := by linear_combination hw - (cube hw)
  have g : (w-w^2)^2 = -3 := by linear_combination hw + (w-2)*(cube hw)
  have d : Δ (s U) (t w U) (u w U) =
      (1-w)*(w^2-1)*(w-w^2)*((1-(-U))*(1-w*(-U))*(1-w^2*(-U))) := by
    rw [Δ,a,b,c]
    ring
  rw [d, f, norm_factor hw, mul_pow, mul_pow, g]
  ring

variable [CharZero F]

/-- The map from the radical cover, including its denominator check. -/
theorem value {w r U B C : F} (hw : w^2+w+1=0)
    (hr : r^2 = -B/C) (h1 : 1-r ≠ 0) (hU : U^3 = (1+r)/(1-r)) :
    (Δ (s U) (t w U) (u w U))^2 ≠ 0 ∧ Φ (s U) (t w U) (u w U) = B/C := by
  have hd : 1+U^3 = 2/(1-r) := by rw [hU]; field_simp; ring
  have hn : 1-U^3 = -r*(1+U^3) := by rw [hU]; field_simp; ring
  have hp : 1+U^3 ≠ 0 := by rw [hd]; exact div_ne_zero (by norm_num) h1
  constructor
  · rw [discriminant hw]
    exact mul_ne_zero (by norm_num) (pow_ne_zero 2 hp)
  · rw [Φ,product hw,discriminant hw,hn,mul_pow,neg_sq,hr]
    field_simp

omit [CharZero F] in
theorem direction_det {w : F} (x y : F) :
    s x * t w y - t w x * s y = (w-w^2)*(y-x) := by
  unfold s t
  ring

/-- Off-diagonal entry in the sum over the six permutations. -/
theorem gram_cross {x y z : ℂ} (hs : x+y+z = 0) :
    star x*y + star x*z + star y*x + star y*z + star z*x + star z*y =
      -(star x*x+star y*y+star z*z) := by
  linear_combination (star x + star y + star z)*hs

end QuadraticFermat.Cover
