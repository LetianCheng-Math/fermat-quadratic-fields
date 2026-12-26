import QuadraticFermat.Constants
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.LinearCombination
open MeasureTheory Set intervalIntegral
open Real
noncomputable section
namespace QuadraticFermat

def flag (c d w u : ℝ) := min (w*u) (min d (2*c-w*u))
def kernel (c d w u : ℝ) := flag c d w u / u^2
def gain (c d w S : ℝ) := 3/4*((∫ u in (1:ℝ)..3, kernel c d w u) - S*w)

lemma regular (c d w : ℝ) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    IntervalIntegrable (kernel c d w) volume a b := by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le hab]
  unfold kernel flag
  exact (by fun_prop : ContinuousOn (fun u => min (w*u) (min d (2*c-w*u))) (Icc a b)).div
    (by fun_prop) (fun u hu => pow_ne_zero 2 (ha.trans_le hu.1).ne')

lemma segment {a b c d w : ℝ} (ha : 0 < a) (hab : a ≤ b) (r s : ℝ)
    (h : ∀ u ∈ Icc a b, flag c d w u = r*u + s) :
    (∫ u in a..b, kernel c d w u) = (r*log b - s/b) - (r*log a - s/a) := by
  apply integral_eq_sub_of_hasDerivAt (f := fun u => r*log u - s/u) _ (regular c d w ha hab)
  rw [uIcc_of_le hab]
  intro u hu
  have hp := (ha.trans_le hu.1).ne'
  have der := ((Real.hasDerivAt_log hp).const_mul r).sub
    ((hasDerivAt_const u s).div (hasDerivAt_id' u) hp)
  convert der using 1
  unfold kernel
  rw [h u hu]
  field_simp
  ring

/-- Exact evaluation with the second breakpoint truncated at the right endpoint. -/
theorem gain_formula {c d w a b : ℝ} (S : ℝ) (hw : 0 < w)
    (ha : 1 ≤ a) (hab : a ≤ b) (hb : b ≤ 3) (had : w*a = d)
    (hbc : w*b ≤ 2*c-d) (hcut : b = 3 ∨ w*b = 2*c-d) :
    gain c d w S = 3/4*(w*(log (a*b/3) - S) + d*(1/a-1/b) + 2*c*(1/b-1/3)) := by
  have pa : 0 < a := by linarith
  have pb : 0 < b := by linarith
  have e₁ := segment (c:=c) (d:=d) (w:=w) (by norm_num : (0:ℝ)<1) ha w 0 (by
    intro u hu
    have h := mul_le_mul_of_nonneg_left hu.2 hw.le
    have k := mul_le_mul_of_nonneg_left hab hw.le
    rw [flag, min_eq_left (le_min (by linarith) (by linarith)), add_zero])
  have e₂ := segment (c:=c) (d:=d) (w:=w) pa hab 0 d (by
    intro u hu
    have h := mul_le_mul_of_nonneg_left hu.1 hw.le
    have k := mul_le_mul_of_nonneg_left hu.2 hw.le
    rw [flag, min_eq_left (show d ≤ 2*c-w*u by linarith), min_eq_right (by linarith),
       zero_mul, zero_add])
  have e₃ : (∫ u in b..3, kernel c d w u) = (-w*log 3 - 2*c/3) - (-w*log b - 2*c/b) := by
    rcases hcut with rfl|hcut
    · simp
    apply segment pb hb (-w) (2*c)
    intro u hu
    have h := mul_le_mul_of_nonneg_left hu.1 hw.le
    have k := mul_le_mul_of_nonneg_left hab hw.le
    rw [flag, min_eq_right (show 2*c-w*u ≤ d by linarith),
      min_eq_right (by linarith)]
    ring
  unfold gain
  rw [← integral_add_adjacent_intervals (regular c d w (by norm_num) (ha.trans hab))
    (regular c d w pb hb), ← integral_add_adjacent_intervals
    (regular c d w (by norm_num) ha) (regular c d w pa hab), e₁, e₂, e₃,
    log_one, Real.log_div (by positivity) (by norm_num), Real.log_mul pa.ne' pb.ne']
  ring

/-- A single comparison proves superadditivity, positive homogeneity in the
second summand, and monotonicity in the two admissible bounds. -/
lemma gain_extension (c d w r s t C D S η : ℝ) (hp : 0 ≤ η)
    (hc : c + η*r ≤ C) (hd : d + η*s ≤ D) :
    gain c d w S + η*gain r s t S ≤ gain C D (w+η*t) S := by
  have reg (x y z : ℝ) := regular x y z (by norm_num : (0:ℝ)<1) (by norm_num : (1:ℝ)≤3)
  have le := integral_mono_on (by norm_num : (1:ℝ) ≤ 3)
    ((reg c d w).add ((reg r s t).const_mul η)) (reg C D (w+η*t)) (by
      intro u _
      change kernel c d w u + η*kernel r s t u ≤ kernel C D (w+η*t) u
      unfold kernel
      rw [← mul_div_assoc, ← add_div]
      apply div_le_div_of_nonneg_right _ (sq_nonneg u)
      have l (a b v : ℝ) : flag a b v u ≤ v*u := min_le_left _ _
      have m (a b v : ℝ) : flag a b v u ≤ b :=
        (min_le_right _ _).trans (min_le_left _ _)
      have n (a b v : ℝ) : flag a b v u ≤ 2*a-v*u :=
        (min_le_right _ _).trans (min_le_right _ _)
      apply le_min
      · linarith only [l c d w, mul_le_mul_of_nonneg_left (l r s t) hp]
      apply le_min
      · linarith only [hd,m c d w,mul_le_mul_of_nonneg_left (m r s t) hp]
      · linarith only [hc,n c d w,mul_le_mul_of_nonneg_left (n r s t) hp])
  change (∫ x in (1:ℝ)..3, kernel c d w x + η*kernel r s t x) ≤ _ at le
  rw [integral_add (reg c d w) ((reg r s t).const_mul η), intervalIntegral.integral_const_mul] at le
  unfold gain
  linarith only [le]

theorem zero_gain {d : ℝ} (hd : d ≤ 0) (S : ℝ) : gain 0 d 0 S = d/2 := by
  have e := segment (c:=0) (d:=d) (w:=0) (by norm_num : (0:ℝ)<1)
    (by norm_num : (1:ℝ) ≤ 3) 0 d (by
      intro u _
      simp [flag, min_eq_left hd, min_eq_right hd])
  rw [gain,e]
  ring

end QuadraticFermat
