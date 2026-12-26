import QuadraticFermat.Upper
import QuadraticFermat.Weights
import QuadraticFermat.Cutoffs

noncomputable section
namespace QuadraticFermat
open Real

/-- Local inputs to the comparison. In the inactive case both masses vanish.
The coefficient μ includes both the local degree and the logarithm of the prime. -/
structure Row where
  r : Place
  j : Bool
  dir : Fin 6
  μ : ℝ
  m : ℝ
  c : ℝ
  d : ℝ
  nonneg : 0 ≤ μ
  valid : (m = 0 ∧ c = 0 ∧ d ≤ 0 ∧ -2*allowance r ≤ d) ∨
    (threshold r ≤ m ∧ m/2+offset j r ≤ c ∧ m/2+offset j r-loss r ≤ d)

namespace Row
def B (v : Row) : ℝ := if v.j then 0 else v.m
def C (v : Row) : ℝ := if v.j then v.m else 0
def G (v : Row) (w : ℝ) := gain v.c v.d w (charge v.j)
def validWeight (v : Row) (w : ℝ) :=
  0.16*v.B + 0.14*v.C ≤ w ∧ w ≤ 0.56*v.c

theorem chooseWeight (v : Row) :
    ∃ w, v.validWeight w ∧ 0.1647*v.B + 0.0651*v.C - allowance v.r ≤ v.G w := by
  rcases v.valid with ⟨hm,hc,hd,ha⟩|⟨hm,hc,hd⟩
  · refine ⟨0, ?_, ?_⟩
    · simp [validWeight,B,C,hm,hc]
    · simp only [G, B, C, hm, hc, zero_gain hd, ite_self]
      linarith
  obtain ⟨w,lo,up,hg⟩ := admissible_weight v.r v.j v.m v.c v.d hm hc hd
  refine ⟨w, ⟨?_,up⟩, ?_⟩
  · cases hj : v.j <;> simp [B,C,hj,slope] at lo ⊢ <;> linarith
  · cases hj : v.j <;> simp [B,C,hj,G,rate] at hg ⊢ <;> linarith
end Row

open Filter
open scoped Topology

def twoTheta := -eulerMascheroniConstant - log (2*π) + 3/2*log 3 - log 2

/-- The varying rows in the matrix argument. Z k is the logarithm of the
denominator used at step k. No convergence assumption on Z itself is needed. -/
structure MatrixEstimates {n : ℕ} (v : Fin n → Row) (w : Fin n → ℝ) (star : ℝ) where
  Z : ℕ → ℝ
  J : ℕ → ℝ
  δ : ℕ → ℝ
  S : ℕ → Fin n → ℝ
  jlim : Tendsto (fun k => J k / 2 - Z k) atTop (𝓝 (log 6 / 2))
  dlim : Tendsto (fun k => δ k - Z k) atTop (𝓝 (-star))
  slim : ∀ i, Tendsto (fun k => S k i) atTop (𝓝 (charge (v i).j))
  raw : ∀ k, 4/3*(∑ i, (v i).μ * gain (v i).c (v i).d (w i) (S k i)) + 4/3*δ k ≤
    2/3*(J k + 2*log 3 + 2*twoTheta)

theorem matrix_limit {n : ℕ} {v : Fin n → Row} {w : Fin n → ℝ} {star : ℝ}
    (t : MatrixEstimates v w star) :
    (∑ i, (v i).μ * (v i).G (w i)) ≤ star + spectralFee := by
  have left : Tendsto (fun k => ∑ i, (v i).μ * gain (v i).c (v i).d (w i) (t.S k i))
      atTop (𝓝 (∑ i, (v i).μ * (v i).G (w i))) := by
    apply tendsto_finsetSum
    intro i _
    unfold Row.G gain
    exact tendsto_const_nhds.mul (tendsto_const_nhds.mul
      (tendsto_const_nhds.sub ((t.slim i).mul tendsto_const_nhds)))
  have right := ((t.jlim.sub t.dlim).add_const (log 3)).add_const twoTheta
  have h := le_of_tendsto_of_tendsto left right (Eventually.of_forall (fun k => by
    dsimp
    linarith only [t.raw k]))
  unfold twoTheta at h
  unfold spectralFee
  linarith only [h]

/-- Local-to-global input, with the spectral comparison exposed as a hypothesis.
The hypotheses do not include the claimed height bound, stability or any cutoff. -/
structure Comparison (p : ℕ) (h D : ℝ) where
  size : ℕ
  v : Fin size → Row
  star : ℝ
  B : p*h-log 2 ≤ ∑ i, (v i).μ * (v i).B
  C : p*h-h-log 2 ≤ ∑ i, (v i).μ * (v i).C
  error : (∑ i, (v i).μ * allowance (v i).r) ≤ D/4 + 0.52*log 3
  lift : Lift p h star
  concentration : ∀ a : Fin 6,
    (∑ i, if (v i).dir = a then (v i).μ * (v i).c else 0) ≤ star + charge true
  matrices : ∀ w : Fin size → ℝ, (∀ i, (v i).validWeight (w i)) →
    (∀ a : Fin 6, 2/3 < (∑ i, (v i).μ * w i)/2 -
      ∑ i, if (v i).dir = a then (v i).μ * w i else 0) →
    Nonempty (MatrixEstimates v w star)

variable {p : ℕ} {h D : ℝ}

theorem stability (hp : 17 ≤ p) (hh : 0 ≤ h) (big : 31 < p*h)
    (t : Comparison p h D) (w : Fin t.size → ℝ)
    (hw : ∀ i, (t.v i).validWeight (w i)) (a : Fin 6) :
    2/3 < (∑ i, (t.v i).μ * w i)/2 -
      ∑ i, if (t.v i).dir = a then (t.v i).μ * w i else 0 := by
  have total : 0.16*(∑ i, (t.v i).μ*(t.v i).B) + 0.14*(∑ i, (t.v i).μ*(t.v i).C)
      ≤ ∑ i, (t.v i).μ*w i := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ => by
      linarith only [mul_le_mul_of_nonneg_left (hw i).1 (t.v i).nonneg]
  have bound : (∑ i, if (t.v i).dir = a then (t.v i).μ*w i else 0) ≤
      0.56*(∑ i, if (t.v i).dir = a then (t.v i).μ*(t.v i).c else 0) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    split
    · linarith only [mul_le_mul_of_nonneg_left (hw i).2 (t.v i).nonneg]
    · simp
  have hf : (17 : ℝ) ≤ p := by exact_mod_cast hp
  have ch : charge true ≤ 0.622 := by
    apply (charge_le true).trans
    norm_num [cap]
  linarith only [total, bound, t.B,t.C,t.concentration a,t.lift.upper,ch,
    log_two_lt_d9,log_three_lt_d9,big,mul_le_mul_of_nonneg_right hf hh]

theorem comparison_height (hp : 17 ≤ p) (hh : 0 ≤ h) (hd : 0 ≤ D)
    (t : Comparison p h D) : heightBound p h D := by
  unfold heightBound
  by_cases big : 31 < p*h
  · choose w hw hg using fun i => (t.v i).chooseWeight
    obtain ⟨mat⟩ := t.matrices w hw (stability hp hh big t w hw)
    have upper := matrix_limit mat
    have lower :
        0.1647*(∑ i, (t.v i).μ*(t.v i).B) + 0.0651*(∑ i, (t.v i).μ*(t.v i).C) -
        (∑ i, (t.v i).μ * allowance (t.v i).r) ≤
        ∑ i, (t.v i).μ * (t.v i).G (w i) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
        ← Finset.sum_sub_distrib]
      exact Finset.sum_le_sum fun i _ => by
        linarith only [mul_le_mul_of_nonneg_left (hg i) (t.v i).nonneg]
    linarith only [t.B,t.C,t.error,t.lift.upper,upper,lower,spectralFee_bound,
      log_two_lt_d9,log_three_lt_d9]
  · linarith

theorem comparison_cutoffs {L : ℕ} (hp : 17 ≤ p) (hl : 1 ≤ L)
    (hsmall : log 2/2 ≤ h) (hmin : log 3 ≤ D)
    (hL : log L ≤ log 2 + 2*h - D/2) (t : Comparison p h D) :
    p < 127 ∧ L ≤ limit p :=
  cutoffs hp hl hsmall hmin hL (comparison_height hp (by linarith [log_two_gt_d9])
    (by linarith [log_three_gt_d9]) t)

end QuadraticFermat
