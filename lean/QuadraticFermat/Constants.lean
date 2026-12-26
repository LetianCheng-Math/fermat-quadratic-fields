import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr

/-! Constants for the T = 3 comparison. All inequalities here are in ℝ. -/
noncomputable section
namespace QuadraticFermat
open Real Filter
set_option maxHeartbeats 1800000

def series (x : ℝ) :=
  let t := (x-1)/(x+1)
  2*(t + t^3/3 + t^5/5 + t^7/7 + t^9/9 + t^11/11)

lemma series_le_log {x : ℝ} (hx : 1 ≤ x) : series x ≤ log x := by
  let t := (x-1)/(x+1)
  have ht : 0 ≤ t := div_nonneg (by linarith) (by linarith)
  have hu : t < 1 := (div_lt_one (by linarith : 0 < x+1)).mpr (by linarith)
  have he : (1+t)/(1-t) = x := by
    rw [div_eq_iff (by linarith : 1-t ≠ 0)]
    unfold t
    field_simp
    ring
  have hi := Real.sum_range_le_log_div ht hu 6
  rw [he] at hi
  norm_num [Finset.sum_range_succ] at hi
  change 2*(t + t^3/3 + t^5/5 + t^7/7 + t^9/9 + t^11/11) ≤ log x
  linarith

def rate (j : Bool) : ℝ := if j then 0.0651 else 0.1647
def charge (j : Bool) : ℝ := log 2 / 2 + (if j then log 3 else -log 3) / 4
def cap (j : Bool) : ℝ :=
  0.6931471808 / 2 + (if j then 1.0986122888 else -1.0986122885) / 4
theorem charge_le (j : Bool) : charge j ≤ cap j := by
  cases j <;> norm_num [charge, cap] <;>
    linarith [log_two_lt_d9, log_three_lt_d9, log_three_gt_d9]

lemma logPi_lower : 1.14472 < log π := by
  have hp := Real.pi_gt_d6
  have h := (series_le_log (x := 3.141592/2) (by norm_num)).trans
    (Real.log_le_log (by norm_num) (show (3.141592:ℝ)/2 ≤ π/2 by linarith))
  rw [Real.log_div (by positivity) (by norm_num)] at h
  norm_num [series] at h
  linarith [log_two_gt_d9]


open scoped Topology

/-- The trapezoid error bound for the harmonic numbers. -/
private lemma log_step (x : ℝ) (h : 0 < x) :
    log (x+1) - log x ≤ (1/x + 1/(x+1))/2 := by
  have hp : 1 ≤ (x+1)/x := (one_le_div h).mpr (by linarith)
  have e := self_le_sinh_iff.mpr (log_nonneg hp)
  rw [sinh_eq, exp_neg, exp_log (by positivity : 0 < (x+1)/x),
    Real.log_div (by positivity) h.ne'] at e
  refine e.trans_eq ?_
  field_simp
  ring

theorem harmonic_lower (n : ℕ) (hn : 0 < n) :
    (harmonic n : ℝ) - log n - 1/(2*n) ≤ eulerMascheroniConstant := by
  let f (k : ℕ) := (harmonic k : ℝ) - log k - 1/(2*k)
  have step (k : ℕ) (hk : 0 < k) : f k ≤ f (k+1) := by
    dsimp [f]
    rw [harmonic_succ]
    push_cast
    have h := log_step k (by positivity)
    simp only [one_div, mul_inv_rev] at h ⊢
    linarith
  have ht : Tendsto f atTop (𝓝 eulerMascheroniConstant) := by
    have z : Tendsto (fun k : ℕ => 1/(2*(k:ℝ))) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num))
    simpa only [sub_zero] using tendsto_harmonic_sub_log.sub z
  apply le_of_tendsto_of_tendsto tendsto_const_nhds ht
  filter_upwards [eventually_ge_atTop n] with k hk
  change f n ≤ f k
  induction k, hk using Nat.le_induction with
  | base => exact le_rfl
  | succ k h ih => exact ih.trans (step k (hn.trans_le h))

theorem gamma_lower : 0.57718 < eulerMascheroniConstant := by
  have hh : (474389/100000 : ℚ) < harmonic 64 := by
    norm_num [harmonic, Finset.sum_range_succ]
  have he : (474389/100000 : ℝ) < (harmonic 64 : ℝ) := by
    have e : (((474389/100000 : ℚ)) : ℝ) < (harmonic 64 : ℝ) := Rat.cast_lt.mpr hh
    norm_num at e ⊢
  apply lt_of_lt_of_le _ (harmonic_lower 64 (by decide))
  rw [show ((64 : ℕ) : ℝ) = 2^6 by norm_num, log_pow]
  push_cast
  linarith [log_two_lt_d9]

def spectralFee : ℝ :=
  (5/2)*log 3 - log 2 - eulerMascheroniConstant - log (2*π) + log 6/2

theorem spectralFee_bound : spectralFee < 0.5343 := by
  unfold spectralFee
  rw [Real.log_mul (by norm_num) pi_pos.ne', show (6 : ℝ) = 2*3 by norm_num,
      Real.log_mul (by norm_num) (by norm_num)]
  linarith [log_three_lt_d9, log_two_gt_d9, gamma_lower, logPi_lower]

end QuadraticFermat
