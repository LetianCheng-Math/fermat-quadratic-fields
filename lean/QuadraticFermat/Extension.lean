import QuadraticFermat.Slots
import Mathlib.FieldTheory.Normal.Closure

open NumberField
namespace QuadraticFermat.Arithmetic

variable {K : Type*} [Field K] [NumberField K]

/-- Work inside the algebraic closure of the rationals so that the auxiliary
field lives in the universe used by the spectral inequality. -/
theorem common_field {p : ℕ} {x y : K} (t : Triple p x y) :
    ∃ (E : Type) (_ : Field E) (_ : NumberField E),
      IsGalois ℚ E ∧ IsTotallyComplex E ∧ Nonempty (CoverPoint E t) := by
  classical
  let A := AlgebraicClosure ℚ
  let i : K →ₐ[ℚ] A := IsAlgClosed.lift
  obtain ⟨d,hd⟩ := IsAlgClosed.exists_pow_nat_eq (-3:A) (by decide : 0 < 2)
  let w := (d-1)/2
  have hw : w^2+w+1=0 := by unfold w; linear_combination hd/4
  obtain ⟨r,hr⟩ := IsAlgClosed.exists_pow_nat_eq (i (-(t.a/t.b)^p)) (by decide : 0 < 2)
  obtain ⟨u,hu⟩ := IsAlgClosed.exists_pow_nat_eq (1-r) (by decide : 0 < 3)
  obtain ⟨v,hv⟩ := IsAlgClosed.exists_pow_nat_eq (1+r) (by decide : 0 < 3)
  let S : Set A := {w,r,u,v}
  have : Finite S := (show S.Finite by simp [S]).to_subtype
  have : FiniteDimensional ℚ i.fieldRange :=
    Module.Finite.equiv i.equivFieldRange.toLinearEquiv
  have : FiniteDimensional ℚ (IntermediateField.adjoin ℚ S) :=
    IntermediateField.finiteDimensional_adjoin (fun z _ => Algebra.IsIntegral.isIntegral z)
  let L := i.fieldRange ⊔ IntermediateField.adjoin ℚ S
  let F := IntermediateField.normalClosure ℚ L A
  have : FiniteDimensional ℚ F := normalClosure.is_finiteDimensional ℚ L A
  let nf := NumberField.of_module_finite ℚ F
  have sub : L ≤ F := IntermediateField.le_normalClosure L
  have incl : S ⊆ (F : Set A) := fun _ h =>
    sub ((le_sup_right : IntermediateField.adjoin ℚ S ≤ L) (IntermediateField.subset_adjoin ℚ S h))
  let j : K →ₐ[ℚ] F := i.codRestrict F.toSubalgebra (fun z =>
    sub ((le_sup_left : i.fieldRange ≤ L) (show i z ∈ i.fieldRange from ⟨z,rfl⟩)))
  let W : F := ⟨w,incl (by simp [S])⟩
  let R : F := ⟨r,incl (by simp [S])⟩
  let U : F := ⟨u,incl (by simp [S])⟩
  let V : F := ⟨v,incl (by simp [S])⟩
  have he : W^2+W+1=0 := by apply Subtype.ext; exact hw
  have tc : IsTotallyComplex F := by
    constructor
    intro z
    apply InfinitePlace.not_isReal_iff_isComplex.mp
    intro hz
    let f := InfinitePlace.embedding_of_isReal hz
    have h : f W ^ 2 + f W + 1 = 0 := by simpa using congrArg f he
    nlinarith [sq_nonneg (2*f W+1)]
  exact ⟨F,inferInstance,nf,IsGalois.mk,tc,⟨⟨j.toRingHom,R,W,U,V,he,
    by apply Subtype.ext; exact hr, by apply Subtype.ext; exact hu,
    by apply Subtype.ext; exact hv⟩⟩⟩

end QuadraticFermat.Arithmetic
