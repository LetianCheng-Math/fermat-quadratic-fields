import QuadraticFermat.Signed
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

noncomputable section
open Real MeasureTheory Set
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Spectral
namespace QuadraticFermat.Local

lemma width : band.width = 2/3 := by norm_num [Band.width,band]
lemma length : band.len = log 3 := by simp [Band.len,band]

lemma theta_eq : 4*theta band = 2*twoTheta := by
  have pos : 0 < 2*π := by positivity
  unfold theta twoTheta
  simp only [band,div_one,show (3:ℝ)-1=2 by norm_num,log_mul pos.ne' (exp_pos 1).ne',log_exp]
  ring

private lemma scaleMin (x y t : ℝ) (h : 0 ≤ t) :
    min (x*t) (y*t) = min x y*t := by
  rcases le_total x y with e|e
  · rw [min_eq_left e,min_eq_left (mul_le_mul_of_nonneg_right e h)]
  · rw [min_eq_right e,min_eq_right (mul_le_mul_of_nonneg_right e h)]

private lemma integrand {u L : ℝ} (c d w : ℝ) (hu : 0 < u) (hL : 0 < L) :
    min (w*L) (min (2*(c*L)/u - w*L) (d*L/u)) = L * (kernel c d w u * u) := by
  rw [kernel,QuadraticFermat.flag,show min d (2*c-w*u) = min (2*c-w*u) d from min_comm ..]
  have h : 0 ≤ L/u := (div_pos hL hu).le
  rw [show L*(min (w*u) (min (2*c-w*u) d)/u^2*u) =
      min (w*u) (min (2*c-w*u) d)*(L/u) by field_simp,
      ← scaleMin _ _ _ h,← scaleMin _ _ _ h]
  congr 1
  · field_simp
  congr 1 <;> field_simp

/-- The measure in Flag.psi is the pushforward by exp. On [1,3) this
gives the interval integral in the gain formula, including the log factor. -/
theorem psi_eq (F : Flag) {c d w L : ℝ} (hc : F.c = c*L) (hd : F.d = d*L)
    (hw : F.w = w*L) (hL : 0 < L) :
    F.psi band = L * ∫ u in (1:ℝ)..3, kernel c d w u := by
  have embed : MeasurableEmbedding exp :=
    continuous_exp.measurableEmbedding exp_injective
  have pre : exp ⁻¹' (band : Set ℝ) = Ico 0 (log 3) := by
    ext u
    change 1 ≤ exp u ∧ exp u < 3 ↔ 0 ≤ u ∧ u < log 3
    rw [one_le_exp_iff,lt_log_iff_exp_lt (by norm_num)]
  have cont : ContinuousOn (kernel c d w) (exp '' Set.uIcc 0 (log 3)) := by
    unfold kernel QuadraticFermat.flag
    refine (by fun_prop : ContinuousOn
      (fun u => min (w*u) (min d (2*c-w*u))) (exp '' Set.uIcc 0 (log 3))).div
      (by fun_prop) ?_
    rintro _ ⟨u,_,rfl⟩
    positivity
  have sub := intervalIntegral.integral_comp_mul_deriv' (a:=0) (b:=log 3)
    (f:=exp) (f':=exp) (fun x _ => hasDerivAt_exp x) continuous_exp.continuousOn cont
  rw [exp_zero,exp_log (by norm_num)] at sub
  rw [Flag.psi,embed.setIntegral_map,pre,integral_Ico_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (log_nonneg (by norm_num : (1:ℝ) ≤ 3)),
    ← sub, ← intervalIntegral.integral_const_mul,hc,hd,hw]
  apply intervalIntegral.integral_congr
  intro u _
  exact integrand c d w (exp_pos _) hL

end QuadraticFermat.Local
