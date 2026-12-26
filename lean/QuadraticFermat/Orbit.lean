import QuadraticFermat.IntegralRows

noncomputable section
open Real NumberField QuadraticFermat.Local QuadraticFermat.Cover
open scoped Matrix BigOperators
namespace QuadraticFermat.Arithmetic

variable {E : Type} [Field E]

structure Triangle (E : Type) [Field E] where
  a : E
  b : E
  c : E
  sum : a+b+c = 0
  prod : a*b*c ≠ 0
  disc : Δ a b c ^ 2 ≠ 0

namespace Triangle
variable (T : Triangle E)

def invariant := Φ T.a T.b T.c

def pairs : Fin 6 → Fin 2 → E :=
  ![![T.a,T.b],![T.a,T.c],![T.b,T.a],![T.b,T.c],![T.c,T.a],![T.c,T.b]]

def line (j : Fin 6) : Fin 2 → E := ![1,T.pairs j 1 / T.pairs j 0]

lemma first (j : Fin 6) : T.pairs j 0 ≠ 0 := by
  have h := T.prod
  simp only [ne_eq,mul_eq_zero,not_or] at h
  fin_cases j <;> simp [pairs,h]

lemma nz (j : Fin 6) : T.line j ≠ 0 := fun e =>
  one_ne_zero (α:=E) (congrFun e 0)

variable [CharZero E]

def map (g : Gal(E/ℚ)) : Triangle E where
  a := g T.a
  b := g T.b
  c := g T.c
  sum := by simpa using congrArg g T.sum
  prod := by simpa using (map_ne_zero g).mpr T.prod
  disc := by simpa [Δ] using (map_ne_zero g).mpr T.disc

lemma map_invariant (g : Gal(E/ℚ)) : (T.map g).invariant = g T.invariant := by
  simp [invariant,map,Φ,Δ,map_ofNat]

lemma map_zero (g : Gal(E/ℚ)) : (T.map g).line 0 = g ∘ T.line 0 := by
  funext i
  fin_cases i <;> simp [line,pairs,map]

set_option maxHeartbeats 1200000 in
omit [CharZero E] in
lemma six_factors (x y z a b c : E) (s : x+y+z=0) (u : a+b+c=0) :
    4*((x*b-y*a)*(x*b-z*a)*(y*b-x*a)*(y*b-z*a)*(z*b-x*a)*(z*b-y*a)) =
      (x*y*z)^2 * (Δ a b c)^2 - (a*b*c)^2 * (Δ x y z)^2 := by
  have hz : z = -x-y := by linear_combination s
  have hc : c = -a-b := by linear_combination u
  subst z c
  unfold Δ
  ring

lemma covers (U : Triangle E) (h : T.invariant = U.invariant) :
    ∃ j, T.line j = U.line 0 := by
  have e := (div_eq_div_iff T.disc U.disc).mp h
  have p := six_factors T.a T.b T.c U.a U.b U.c T.sum U.sum
  have eq : (T.a*U.b-T.b*U.a)*(T.a*U.b-T.c*U.a)*(T.b*U.b-T.a*U.a)*
      (T.b*U.b-T.c*U.a)*(T.c*U.b-T.a*U.a)*(T.c*U.b-T.b*U.a) = 0 := by
    linear_combination p/4 + e/108
  have key (j : Fin 6) (he : T.pairs j 0 * U.b - T.pairs j 1 * U.a = 0) :
      ∃ j, T.line j = U.line 0 := by
    refine ⟨j,?_⟩
    funext i
    fin_cases i
    · rfl
    change T.pairs j 1 / T.pairs j 0 = U.b/U.a
    apply (div_eq_div_iff (T.first j) (show U.a ≠ 0 from U.first 0)).mpr
    linear_combination -he
  simp only [mul_eq_zero] at eq
  rcases eq with ((((e|e)|e)|e)|e)|e
  · exact key 0 e
  · exact key 1 e
  · exact key 2 e
  · exact key 3 e
  · exact key 4 e
  · exact key 5 e

end Triangle
end QuadraticFermat.Arithmetic
