import QuadraticFermat.Translate
noncomputable section
open Real Filter Matrix
open OAI.NumberTheory.Beal.Spectral
open scoped Topology Matrix BigOperators
namespace QuadraticFermat.Local

abbrev M₂ := Matrix (Fin 2) (Fin 2) ℂ
def target : M₂ :=
  !![4*(Real.sqrt 3:ℂ),-2*(Real.sqrt 3:ℂ);-2*(Real.sqrt 3:ℂ),4*(Real.sqrt 3:ℂ)]

/-- Numerator of the quadratic form on the inverse matrix. -/
def form (a b : ℂ) (M : M₂) :=
  a^2*M 1 1 - a*b*(M 0 1 + M 1 0) + b^2*M 0 0

theorem target_det : target.det = 36 := by
  have h : (Real.sqrt 3 : ℂ)^2 = 3 := by exact_mod_cast Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
  simp [target,Matrix.det_fin_two]
  linear_combination 12*h

theorem target_form {a b d : ℤ} (h : a^2+a*b+b^2=d) :
    form a b target = 4*(Real.sqrt 3:ℂ)*d := by
  have e : (a:ℂ)^2+a*b+b^2=d := by exact_mod_cast h
  simp [form,target]
  linear_combination 4*(Real.sqrt 3:ℂ)*e

private lemma fee_adjugate (F : Flag) (M : M₂) :
    let a : Fin 2 → ℂ := fun i => F.α i
    (a ᵥ* M⁻¹) ⬝ᵥ a = M.det⁻¹ * form (F.α 0) (F.α 1) M := by
  dsimp only
  rw [Matrix.inv_def,Ring.inverse_eq_inv,Matrix.adjugate_fin_two]
  simp [Matrix.vecMul,dotProduct,Fin.sum_univ_two,form]
  ring

lemma fee_normalize (F : Flag) (M : M₂) (r : ℂ) (hr : r ≠ 0)
    (hd : (r • M).det ≠ 0) (hq : form (F.α 0) (F.α 1) (r • M) ≠ 0) :
    F.fee M = log ‖form (F.α 0) (F.α 1) (r • M)‖/2 - log ‖(r • M).det‖/4 := by
  have eq : form (F.α 0) (F.α 1) (r • M) = r * form (F.α 0) (F.α 1) M := by
    simp [form]; ring
  rw [det_smul,Fintype.card_fin] at hd
  rw [eq] at hq
  have hn := right_ne_zero_of_mul hd
  have hf := right_ne_zero_of_mul hq
  unfold Flag.fee
  dsimp only
  rw [fee_adjugate,eq,det_smul,Fintype.card_fin,norm_mul,norm_inv,norm_mul,norm_mul,norm_pow,
    log_mul (inv_ne_zero (norm_ne_zero_iff.mpr hn)) (norm_ne_zero_iff.mpr hf),
    log_mul (norm_ne_zero_iff.mpr hr) (norm_ne_zero_iff.mpr hf),
    log_mul (pow_ne_zero 2 (norm_ne_zero_iff.mpr hr)) (norm_ne_zero_iff.mpr hn),
    log_inv,log_pow]
  push_cast
  ring

def Approaches (A : ℕ → M₂) : Prop :=
  ∀ i j, Tendsto (fun k => A k i j) atTop (𝓝 (target i j))

lemma Approaches.det {A : ℕ → M₂} (h : Approaches A) :
    Tendsto (fun k => (A k).det) atTop (𝓝 36) := by
  rw [← target_det]
  simp only [Matrix.det_fin_two]
  exact ((h 0 0).mul (h 1 1)).sub ((h 0 1).mul (h 1 0))

lemma Approaches.quad {A : ℕ → M₂} (h : Approaches A) (a b : ℂ) :
    Tendsto (fun k => form a b (A k)) atTop (𝓝 (form a b target)) := by
  unfold form
  exact (((h 1 1).const_mul _).sub (((h 0 1).add (h 1 0)).const_mul _)).add
    ((h 0 0).const_mul _)

private lemma at_target (j : Bool) :
    log ‖(4:ℂ)*(Real.sqrt 3:ℂ)*(if j then (3:ℤ) else 1)‖/2 - log ‖(36:ℂ)‖/4 =
      charge j := by
  have e : log 36 = 2*(log 2 + log 3) := by
    rw [show (36:ℝ) = (2*3)^2 by norm_num,log_pow,log_mul (by norm_num) (by norm_num)]
    norm_num
  have f : log 4 = 2*log 2 := by
    rw [show (4:ℝ) = 2^2 by norm_num,log_pow]; norm_num
  cases j <;> norm_num [charge,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _),Real.log_mul,Real.log_sqrt] <;>
    linarith

theorem fee_limit (F : Flag) (j : Bool)
    (cost : F.α 0 ^2 + F.α 0 * F.α 1 + F.α 1 ^2 = if j then 3 else 1)
    (A : ℕ → M₂) (r : ℕ → ℂ) (hr : ∀ k, r k ≠ 0)
    (h : Approaches (fun k => r k • A k)) :
    Tendsto (fun k => F.fee (A k)) atTop (𝓝 (charge j)) := by
  have hq := h.quad (F.α 0) (F.α 1)
  rw [target_form cost] at hq
  have n : (4:ℂ)*(Real.sqrt 3:ℂ)*(if j then (3:ℤ) else 1) ≠ 0 := by
    cases j <;> norm_num
  have d : (36:ℂ) ≠ 0 := by norm_num
  rw [← at_target j]
  apply Tendsto.congr' _ (((hq.norm.log (norm_ne_zero_iff.mpr n)).div_const 2).sub
    ((h.det.norm.log (norm_ne_zero_iff.mpr d)).div_const 4))
  filter_upwards [hq.eventually_ne n,h.det.eventually_ne d] with k hk he
  exact (fee_normalize F (A k) (r k) (hr k) he hk).symm


theorem det_limit (A : ℕ → M₂) (r : ℕ → ℂ) (hr : ∀ k, r k ≠ 0)
    (h : Approaches (fun k => r k • A k)) :
    Tendsto (fun k => log ‖(A k).det‖/2/2 - (-log ‖r k‖/2))
      atTop (𝓝 (log 6/2)) := by
  have d : (36:ℂ) ≠ 0 := by norm_num
  have e : log ‖(36:ℂ)‖ / 4 = log 6/2 := by
    norm_num
    rw [show (36:ℝ) = 6^2 by norm_num,log_pow]
    norm_num
    ring
  rw [← e]
  apply Tendsto.congr' _ ((h.det.norm.log (norm_ne_zero_iff.mpr d)).div_const 4)
  filter_upwards [h.det.eventually_ne d] with k he
  change (r k • A k).det ≠ 0 at he
  rw [Matrix.det_smul] at he
  rw [Matrix.det_smul,Fintype.card_fin,norm_mul,norm_pow,log_mul
    (pow_ne_zero 2 (norm_ne_zero_iff.mpr (hr k))) (norm_ne_zero_iff.mpr (right_ne_zero_of_mul he)),log_pow]
  push_cast
  ring

theorem expect_limit {ι : Type*} [Fintype ι] [Nonempty ι] {f : ℕ → ι → ℝ} {a : ℝ}
    (h : ∀ i, Tendsto (fun k => f k i) atTop (𝓝 a)) :
    Tendsto (fun k => 𝔼 i, f k i) atTop (𝓝 a) := by
  conv_rhs => rw [← Fintype.expect_const (ι:=ι) a]
  unfold Finset.expect
  exact (tendsto_finsetSum _ (fun i _ => h i)).const_smul _

end QuadraticFermat.Local
