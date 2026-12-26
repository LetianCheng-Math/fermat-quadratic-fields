import QuadraticFermat.Line
import Mathlib.NumberTheory.NumberField.Discriminant.Basic

noncomputable section
open NumberField Module Real FractionalIdeal
open scoped nonZeroDivisors
namespace QuadraticFermat.Arithmetic

variable {K : Type*} [Field K] [NumberField K]
abbrev FI (K : Type*) [Field K] [NumberField K] := FractionalIdeal (𝓞 K)⁰ K
abbrev Emb (K : Type*) [Field K] [NumberField K] := Fin 2 ≃ (K →ₐ[ℚ] ℂ)

def normI (I : (FI K)ˣ) : ℝ := (absNorm I.val : ℚ)

lemma norm_pos (I : (FI K)ˣ) : 0 < normI I := by
  have h := lt_of_le_of_ne (absNorm_nonneg I.val)
    (Ne.symm (absNorm_eq_zero_iff.not.mpr I.ne_zero))
  unfold normI
  exact_mod_cast h

lemma norm_pair (σ : Emb K) (x : K) :
    ‖σ 0 x‖ * ‖σ 1 x‖ = (|Algebra.norm ℚ x| : ℚ) := by
  have e := Algebra.norm_eq_prod_embeddings ℚ ℂ x
  rw [← Equiv.prod_comp σ, Fin.prod_univ_two] at e
  rw [← norm_mul,← e]
  simp

theorem coordinate_index (I : (FI K)ˣ) (σ : Emb K) (x : K)
    (hx : x ≠ 0) (mem : x ∈ I.val) :
    ∃ q : ℕ, 1 ≤ q ∧ ‖σ 0 x‖*‖σ 1 x‖ = q*normI I ∧
      (q=1 → spanSingleton (𝓞 K)⁰ x = I.val) := by
  let A : FI K := spanSingleton (𝓞 K)⁰ x
  have le : A * I.val⁻¹ ≤ 1 := by
    rw [← FractionalIdeal.le_div_iff_mul_le (inv_ne_zero I.ne_zero),one_div,inv_inv]
    exact spanSingleton_le_iff_mem.mpr mem
  obtain ⟨J,hJ⟩ := le_one_iff_exists_coeIdeal.mp le
  have hn : A ≠ 0 := spanSingleton_eq_zero_iff.not.mpr hx
  have h : A = (J : FI K)*I.val := by rw [hJ,inv_mul_cancel_right₀ I.ne_zero]
  have hj : J ≠ ⊥ := by
    intro e
    apply hn
    rw [h,e,coeIdeal_bot,zero_mul]
  refine ⟨Ideal.absNorm J,Nat.one_le_iff_ne_zero.mpr (Ideal.absNorm_eq_zero_iff.not.mpr hj),?_,?_⟩
  · rw [norm_pair,← FractionalIdeal.absNorm_span_singleton (𝓞 K)]
    change ((absNorm A : ℚ) : ℝ) = _
    rw [h,map_mul,coeIdeal_absNorm,normI]
    push_cast
    rfl
  · intro he
    change A = _
    rw [h,Ideal.absNorm_eq_one_iff.mp he,coeIdeal_top,one_mul]

lemma discr_ideal (I : (FI K)ˣ) :
    Algebra.discr ℚ (basisOfFractionalIdeal K I) =
      (absNorm I.val)^2 * (NumberField.discr K : ℚ) := by
  classical
  let b := integralBasis K
  let c := basisOfFractionalIdeal K I
  let e := b.indexEquiv c
  have t := Algebra.discr_of_matrix_vecMul (⇑b) (b.toMatrix (c.reindex e.symm))
  rw [Basis.toMatrix_map_vecMul, ← Basis.det_apply, Basis.coe_reindex,
    Algebra.discr_reindex] at t
  rw [NumberField.coe_discr,← det_basisOfFractionalIdeal_eq_absNorm K I e,sq_abs,Basis.coe_reindex]
  exact t

def D (K : Type*) [Field K] [NumberField K] : ℝ := Real.log (NumberField.discr K).natAbs

variable [Algebra.IsQuadraticExtension ℚ K]

def embeddings (K : Type*) [Field K] [NumberField K] [Algebra.IsQuadraticExtension ℚ K] :
    Emb K := Fintype.equivOfCardEq (by
  rw [Fintype.card_fin,AlgHom.card,Algebra.IsQuadraticExtension.finrank_eq_two])

lemma discr_lower (K : Type*) [Field K] [NumberField K] [Algebra.IsQuadraticExtension ℚ K] :
    log 3 ≤ D K := by
  have h := NumberField.abs_discr_gt_two (K:=K) (by
    rw [Algebra.IsQuadraticExtension.finrank_eq_two]; decide)
  have t : 3 ≤ (NumberField.discr K).natAbs := by
    rw [← Int.natCast_natAbs] at h
    omega
  exact Real.log_le_log (by norm_num) (by exact_mod_cast t : (3:ℝ) ≤ (NumberField.discr K).natAbs)

def indices (I : (FI K)ˣ) : Free.ChooseBasisIndex ℤ I ≃ Fin 2 :=
  Fintype.equivOfCardEq (by
    rw [Fintype.card_fin,← finrank_eq_card_basis (basisOfFractionalIdeal K I),
      Algebra.IsQuadraticExtension.finrank_eq_two])

def basis (I : (FI K)ˣ) := (basisOfFractionalIdeal K I).reindex (indices I)

lemma coordinates (I : (FI K)ˣ) (x : K) (mem : x ∈ I.val) :
    ∃ a : ℤ × ℤ, eval₂ (basis I 0) (basis I 1) a = x := by
  let b := (fractionalIdealBasis K I.val).reindex (indices I)
  let z : I.val := ⟨x,mem⟩
  refine ⟨(b.repr z 0,b.repr z 1),?_⟩
  have eq := b.sum_repr z
  rw [Fin.sum_univ_two] at eq
  have h := congrArg (fun z : I.val => (z : K)) eq
  simp only [Submodule.coe_add,Submodule.coe_smul_of_tower,zsmul_eq_mul] at h
  unfold eval₂ basis
  simp only [Basis.reindex_apply,basisOfFractionalIdeal_apply]
  simp only [b,Basis.reindex_apply] at h
  exact h

theorem covolume (I : (FI K)ˣ) (σ : Emb K) :
    ‖σ 0 (basis I 0)*σ 1 (basis I 1) - σ 1 (basis I 0)*σ 0 (basis I 1)‖ =
      exp (D K/2)*normI I := by
  have eq := Algebra.discr_eq_det_embeddingsMatrixReindex_pow_two ℚ ℂ (basis I) σ
  rw [Matrix.det_fin_two] at eq
  change _ = (σ 0 (basis I 0) * σ 1 (basis I 1) -
    σ 1 (basis I 0) * σ 0 (basis I 1))^2 at eq
  have d : Algebra.discr ℚ (basis I) = (absNorm I.val)^2 * (NumberField.discr K : ℚ) := by
    rw [basis,Basis.coe_reindex,Algebra.discr_reindex,discr_ideal]
  have pos := norm_pos I
  apply (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [← norm_pow,← eq,d,map_mul,map_pow,norm_mul,norm_pow,mul_pow,
    sq (exp _),← exp_add,add_halves,D,Real.exp_log (by
      exact_mod_cast Int.natAbs_pos.mpr (NumberField.discr_ne_zero K))]
  simp [normI,mul_comm]
end QuadraticFermat.Arithmetic
