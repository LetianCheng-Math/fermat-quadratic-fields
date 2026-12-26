import QuadraticFermat.Constants

noncomputable section
namespace QuadraticFermat
open Real

/-- At one embedding R is the maximum modulus, B and C the moduli of
the two p-th powers. The other quantities are |1-r|^(2/3), |1+r|^(2/3)
and the squared norm of the lifted row. -/
structure Arch (p : ℕ) where
  R : ℝ
  B : ℝ
  C : ℝ
  u : ℝ
  v : ℝ
  W : ℝ
  rpos : 0 < R
  cpos : 0 < C
  upos : 0 ≤ u
  vpos : 0 ≤ v
  wpos : 0 < W
  maxB : B ≤ R^p
  maxC : C ≤ R^p
  cube : (u^3+v^3)*C = 2*(C+B)
  metric : W = √3 * (u+v)

lemma arch_bound {p : ℕ} (t : Arch p) :
    log t.W/2 ≤ log 3/4 + 2*log 2/3 + (p*log t.R-log t.C)/6 := by
  have hu := t.upos
  have hv := t.vpos
  have hw := t.wpos
  have hc := t.cpos
  have hr := t.rpos
  have convex : (t.u+t.v)^3 ≤ 4*(t.u^3+t.v^3) := by
    have h := mul_nonneg (sq_nonneg (t.u-t.v)) (add_nonneg hu hv)
    linarith only [h]
  have scaled : (t.u+t.v)^3*t.C ≤ 2^4*t.R^p := by
    linarith only [mul_le_mul_of_nonneg_right convex hc.le, t.cube, t.maxB,t.maxC]
  have hs : t.W^3*t.C ≤ (√3)^3 * (2^4*t.R^p) := by
    rw [t.metric, mul_pow, mul_assoc]
    exact mul_le_mul_of_nonneg_left scaled (by positivity)
  have le := Real.log_le_log (by positivity) hs
  have z : (0:ℝ) < √3 := by positivity
  rw [log_mul (by positivity) hc.ne', log_mul (pow_ne_zero 3 z.ne') (by positivity),
    log_mul (by norm_num) (by positivity), log_pow,log_pow,log_pow,log_pow,
    log_sqrt (by norm_num)] at le
  push_cast at le
  linarith

/-- The finite component is supplied by the ideal factorization and product formula. -/
structure Lift (p : ℕ) (h star : ℝ) where
  x : Arch p
  y : Arch p
  logNorm : ℝ
  height : 2*h = log x.R + log y.R - logNorm
  finite : star - (log x.W + log y.W)/4 ≤ ((log x.C + log y.C)/2 - p/2*logNorm)/6

theorem Lift.upper {p : ℕ} {h star : ℝ} (t : Lift p h star) :
    star ≤ p*h/6 + log 3/4 + 2*log 2/3 := by
  linarith only [arch_bound t.x, arch_bound t.y, t.finite,
    congrArg (fun y : ℝ => (p:ℝ)*y) t.height]

end QuadraticFermat
