import QuadraticFermat.Gain

noncomputable section
namespace QuadraticFermat
open Real
set_option maxHeartbeats 1500000

/-- The rows occur in the order of the table in the paper. -/
inductive Place where
  | ordinary | ramified | twoRamified | three | threeRamified

open Place

def threshold : Place → ℝ
  | ordinary | three => 17
  | _ => 17/2

def offset (j : Bool) : Place → ℝ
  | twoRamified => 1
  | three | threeRamified => if j then -1/2 else -3/2
  | _ => 0

def loss : Place → ℝ
  | twoRamified => 3
  | _ => 1

def allowance : Place → ℝ
  | ordinary => 0
  | ramified => 0.25
  | twoRamified => 0.50
  | three => 0.52
  | threeRamified => 0.77

def weight (j : Bool) : Place → ℝ
  | ordinary => if j then 3.57 else 4.70
  | ramified => if j then 1.75 else 2.30
  | twoRamified => if j then 1.21 else 2.09
  | three => if j then 3.36 else 3.86
  | threeRamified => if j then 1.48 else 1.43

def slope (j : Bool) : ℝ := if j then 0.14 else 0.16
def c₀ (r : Place) (j : Bool) := threshold r/2 + offset j r
def d₀ (r : Place) (j : Bool) := c₀ r j - loss r

private lemma certify (j : Bool) (c d w target : ℝ)
    (hw : 0 < w)
    (h : let a := d/w
         let b := min 3 ((2*c-d)/w)
         1 ≤ a ∧ a ≤ b ∧ 1 ≤ a*b/3 ∧
         target < 3/4*(w*(series (a*b/3)-cap j) + d*(1/a-1/b) + 2*c*(1/b-1/3))) :
    target < gain c d w (charge j) := by
  let a := d/w
  let b := min 3 ((2*c-d)/w)
  obtain ⟨ha,hab,hp,ht⟩ := h
  have e : w*((2*c-d)/w) = 2*c-d := by field_simp
  have cut : b = 3 ∨ w*b = 2*c-d := by
    rcases min_choice (3:ℝ) ((2*c-d)/w) with h|h
    · exact Or.inl h
    · exact Or.inr (by rw [show b = _ from h,e])
  rw [gain_formula _ hw ha hab (min_le_left ..) (by field_simp)
    ((mul_le_mul_of_nonneg_left (min_le_right ..) hw.le).trans_eq e) cut]
  exact ht.trans_le (by
    have := mul_le_mul_of_nonneg_left (sub_le_sub (series_le_log hp) (charge_le j)) hw.le
    linarith only [this])

theorem table_gain (r : Place) (j : Bool) :
    rate j * threshold r - allowance r + 0.0015 <
      gain (c₀ r j) (d₀ r j) (weight j r) (charge j) := by
  apply certify
  · cases j <;> cases r <;> norm_num [weight]
  · cases j <;> cases r <;>
      norm_num [rate, threshold, allowance, c₀, d₀, offset, loss, weight, min_def, series, cap]

theorem table_weight (r : Place) (j : Bool) :
    slope j * threshold r ≤ weight j r ∧ weight j r ≤ 0.56*c₀ r j := by
  cases j <;> cases r <;> norm_num [slope,threshold,weight,c₀,offset]

/-- All valuations, including the distinct corrections at 2 and 3.
The inputs C,D are the available local bounds. -/
theorem admissible_weight (r : Place) (j : Bool) (m C D : ℝ)
    (hm : threshold r ≤ m) (hc : m/2 + offset j r ≤ C)
    (hd : m/2 + offset j r - loss r ≤ D) :
    ∃ w, slope j*m ≤ w ∧ w ≤ 0.56*C ∧
      rate j*m - allowance r + 0.0015 < gain C D w (charge j) := by
  let η := (m-threshold r)/17
  have hp : 0 ≤ η := by unfold η; linarith
  have hs : m = threshold r + η * 17 := by unfold η; ring
  have hC : c₀ r j + η*c₀ ordinary j ≤ C := by
    change threshold r/2 + offset j r + η*(17/2+0) ≤ C
    linarith
  have hD : d₀ r j + η*d₀ ordinary j ≤ D := by
    change threshold r/2 + offset j r - loss r + η*(17/2+0-1) ≤ D
    linarith
  obtain ⟨l,u⟩ := table_weight r j
  obtain ⟨l',u'⟩ := table_weight ordinary j
  refine ⟨weight j r + η * weight j ordinary, ?_, ?_, ?_⟩
  · rw [hs]
    change slope j*17 ≤ _ at l'
    linarith only [l, mul_le_mul_of_nonneg_left l' hp]
  · linarith only [u,mul_le_mul_of_nonneg_left u' hp,hC]
  · apply lt_of_lt_of_le _ (gain_extension _ _ _ _ _ _ _ _ _ _ hp hC hD)
    have ha := table_gain ordinary j
    simp only [threshold, allowance] at ha
    rw [hs]
    linarith only [table_gain r j, mul_le_mul_of_nonneg_left ha.le hp,hp]

end QuadraticFermat
