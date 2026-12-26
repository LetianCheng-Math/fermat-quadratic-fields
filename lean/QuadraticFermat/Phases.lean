import QuadraticFermat.Orbit

noncomputable section
open Real NumberField QuadraticFermat.Local
open scoped Matrix BigOperators ComplexConjugate
namespace QuadraticFermat.Arithmetic

lemma sq_scale (a : ℂ) (X : Fin 2 → ℂ) :
    sqLength (fun i => a*X i) = ‖a‖^2 * sqLength X := by
  simp only [sqLength,← mul_add,norm_mul,mul_pow]
  ring

variable {E : Type} [Field E]

lemma normalized {X : Fin 2 → E} (hx : X ≠ 0) (σ : E →+* ℂ) :
    sqLength (unitRow σ X) = 1 := by
  have h := CoverPoint.length_pos hx σ
  change sqLength (fun i => factor X σ * σ (X i)) = _
  rw [sq_scale (factor X σ) (fun i => σ (X i)),factor,Complex.norm_real,Real.norm_eq_abs,
    sq_abs,inv_pow,Real.sq_sqrt h.le,inv_mul_cancel₀ h.ne']

lemma herm (u : ℂ) : star u * u = ↑(‖u‖^2) := by
  rw [Complex.star_def,Complex.conj_mul']
  push_cast
  rfl

lemma perm_length (H : Hexad) (j : Fin 6) : sqLength (H.row j) = 1 := by
  have h : ‖H.x‖^2+‖H.y‖^2+‖H.z‖^2 = √3 := by
    apply Complex.ofReal_injective
    simpa only [herm,Complex.ofReal_add] using H.length
  have x : H.y+H.z = -H.x := by linear_combination H.sum
  have y : H.x+H.z = -H.y := by linear_combination H.sum
  have z : H.x+H.y = -H.z := by linear_combination H.sum
  rw [sqLength,div_eq_iff (by positivity),one_mul]
  fin_cases j <;> simp [Hexad.row,orbit,x,y,z,show H.y+H.x= -H.z by rw [add_comm,z],
    show H.z+H.x= -H.y by rw [add_comm,y],show H.z+H.y= -H.x by rw [add_comm,x]] <;>
    linarith

namespace Triangle
variable (T : Triangle E) (σ : E →+* ℂ)

lemma phases :
    ∃ (H : Hexad) (a : Fin 6 → ℂ), (∀ j, star (a j)*a j=1) ∧
      ∀ j i, unitRow σ (T.line j) i = a j * H.row j i := by
  let X := T.pairs 0
  have hx : X ≠ 0 := fun e => T.first 0 (congrFun e 0)
  let d := factor X σ
  have s : d*σ T.a + d*σ T.b + d*σ T.c = 0 := by
    rw [← mul_add,← mul_add,← map_add,← map_add,T.sum,_root_.map_zero,mul_zero]
  have len : ‖d*σ T.a‖^2 + ‖d*σ T.b‖^2 + ‖d*σ T.c‖^2 = √3 := by
    have h := normalized hx σ
    change (‖d*σ T.a‖^2 + ‖d*σ T.b‖^2 + ‖d*σ T.a+d*σ T.b‖^2) / √3 = 1 at h
    rw [show d*σ T.a + d*σ T.b = -(d*σ T.c) by linear_combination s,
      norm_neg,div_eq_iff (by positivity),one_mul] at h
    exact h
  let H : Hexad := ⟨d*σ T.a,d*σ T.b,d*σ T.c,s,by
    simp only [herm,← Complex.ofReal_add,len]⟩
  let a (j : Fin 6) := factor (T.line j) σ / (d * σ (T.pairs j 0))
  have e (j i) : H.row j i = d*σ (T.pairs j i) := by
    fin_cases j <;> fin_cases i <;> rfl
  have eq (j i) : unitRow σ (T.line j) i = a j * H.row j i := by
    have hn := (map_ne_zero σ).mpr (T.first j)
    have hd : d ≠ 0 := factor_ne hx σ
    rw [e]
    fin_cases i <;> simp [unitRow,line,a] <;> field_simp
  refine ⟨H,a,fun j => ?_,eq⟩
  have h := normalized (T.nz j) σ
  rw [show unitRow σ (T.line j) = fun i => a j * H.row j i from funext (eq j),
    sq_scale (a j) (H.row j),perm_length,mul_one] at h
  rw [herm,h,Complex.ofReal_one]

def both (U : Triangle E) (j : Fin 12) := Sum.elim T.line U.line (finSumFinEquiv.symm j)

lemma completion (U : Triangle E) : Nonempty (Completion (fun j => unitRow σ (T.both U j))) := by
  obtain ⟨L,a,ha,hl⟩ := T.phases σ
  obtain ⟨R,b,hb,hr⟩ := U.phases σ
  exact ⟨⟨finSumFinEquiv,L,R,a,b,ha,hb,
    fun j i => by simpa [both] using hl j i,fun j i => by simpa [both] using hr j i⟩⟩

end Triangle
end QuadraticFermat.Arithmetic
