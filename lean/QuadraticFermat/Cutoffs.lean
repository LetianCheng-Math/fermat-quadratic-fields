import QuadraticFermat.Index
import QuadraticFermat.Constants

namespace QuadraticFermat
open Real

private lemma log_split (k : ℕ) (a b : ℝ) (hb : 1 ≤ b) (eq : a = 2^k*b) :
    k*log 2 + series b ≤ log a := by
  rw [eq, log_mul (by positivity) (by linarith), log_pow]
  exact add_le_add le_rfl (series_le_log hb)

/-- D denotes the logarithm of the absolute discriminant. -/
def heightBound (p : ℕ) (h D : ℝ) : Prop :=
  (947/15000*p-0.0651)*h < 2.002 + D/4

private lemma check_limit {p q L M : ℕ} {h D : ℝ}
    (hp : q ≤ p) (hq : 17 ≤ q)
    (hpos : 0 ≤ h) (hmin : log 3 ≤ D)
    (hL : log L ≤ log 2 + 2*h - D/2) (hH : heightBound p h D)
    (hl : 4.004 + log 3/2 ≤ (947/15000*q-0.0651)*(log ((M:ℝ)+1)-log 2+log 3/2)) :
    L ≤ M := by
  by_contra! lt
  have le := log_le_log (by positivity : (0:ℝ) < M+1)
    (show (M:ℝ)+1 ≤ L by exact_mod_cast lt)
  have hqp : (q:ℝ) ≤ p := by exact_mod_cast hp
  have hq' : (17:ℝ) ≤ q := by exact_mod_cast hq
  have pos : 1 ≤ 947/15000*(q:ℝ)-0.0651 := by linarith
  have a := mul_le_mul_of_nonneg_left (le.trans hL) (zero_le_one.trans pos)
  have b := mul_nonneg (sub_nonneg.mpr pos) (sub_nonneg.mpr hmin)
  have c := mul_le_mul_of_nonneg_right hqp hpos
  unfold heightBound at hH
  linarith only [a,b,c,hH,hl]

set_option maxHeartbeats 1500000 in
theorem cutoffs {p L : ℕ} {h D : ℝ} (hp : 17 ≤ p) (hl : 1 ≤ L)
    (hsmall : log 2/2 ≤ h) (hmin : log 3 ≤ D)
    (hL : log L ≤ log 2 + 2*h - D/2) (hH : heightBound p h D) :
    p < 127 ∧ L ≤ limit p := by
  have hpos : 0 ≤ h := by linarith [log_two_gt_d9]
  constructor
  · by_contra! ge
    have hbig : (127 : ℝ) ≤ p := by exact_mod_cast ge
    have hlog := log_nonneg (show (1:ℝ) ≤ L by exact_mod_cast hl)
    unfold heightBound at hH
    linarith only [hH, hsmall, hL, hlog, log_two_gt_d9, mul_le_mul_of_nonneg_right hbig hpos]
  unfold limit
  split
  · rename_i h83
    apply check_limit h83 (by norm_num) hpos hmin hL hH
    have hl' := log_split 1 3 (3/2) (by norm_num) (by norm_num)
    norm_num [series] at hl' ⊢
    linarith only [hl',log_two_gt_d9,log_two_lt_d9,log_three_gt_d9,log_three_lt_d9]
  split
  · rename_i h61
    apply check_limit h61 (by norm_num) hpos hmin hL hH
    have hl' := log_split 2 5 (5/4) (by norm_num) (by norm_num)
    norm_num [series] at hl' ⊢
    linarith only [hl',log_two_gt_d9,log_two_lt_d9,log_three_gt_d9,log_three_lt_d9]
  split
  · rename_i h41
    apply check_limit h41 (by norm_num) hpos hmin hL hH
    have hl' := log_split 3 9 (9/8) (by norm_num) (by norm_num)
    norm_num [series] at hl' ⊢
    linarith only [hl',log_two_gt_d9,log_two_lt_d9,log_three_gt_d9,log_three_lt_d9]
  split
  · rename_i h29
    apply check_limit h29 (by norm_num) hpos hmin hL hH
    have hl' := log_split 4 17 (17/16) (by norm_num) (by norm_num)
    norm_num [series] at hl' ⊢
    linarith only [hl',log_two_gt_d9,log_two_lt_d9,log_three_gt_d9,log_three_lt_d9]
  split
  · rename_i h23
    apply check_limit h23 (by norm_num) hpos hmin hL hH
    have hl' := log_split 5 33 (33/32) (by norm_num) (by norm_num)
    norm_num [series] at hl' ⊢
    linarith only [hl',log_two_gt_d9,log_two_lt_d9,log_three_gt_d9,log_three_lt_d9]
  split
  · rename_i h19
    apply check_limit h19 (by norm_num) hpos hmin hL hH
    have hl' := log_split 6 66 (66/64) (by norm_num) (by norm_num)
    norm_num [series] at hl' ⊢
    linarith only [hl',log_two_gt_d9,log_two_lt_d9,log_three_gt_d9,log_three_lt_d9]
  · apply check_limit hp (by norm_num) hpos hmin hL hH
    have hl' := log_split 6 111 (111/64) (by norm_num) (by norm_num)
    norm_num [series] at hl' ⊢
    linarith only [hl',log_two_gt_d9,log_two_lt_d9,log_three_gt_d9,log_three_lt_d9]

end QuadraticFermat
