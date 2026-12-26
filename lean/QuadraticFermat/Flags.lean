import QuadraticFermat.Active
noncomputable section
open OAI.NumberTheory.Beal
namespace QuadraticFermat.Local
variable {p : ℕ} [Fact p.Prime] {x y : PadicAlgCl p} {a b d e : ℝ}

/-- Coordinates of R(W) for the first direction and R(-W) for the second. -/
def first (j : Bool) (W : PadicAlgCl p) := if j then 1+W else 1-W
def second (j : Bool) (w W : PadicAlgCl p) := if j then w+w^2*W else w-w^2*W

/-- The bases have rows (0,1),(-1,0) and (2,-1),(1,0), respectively. -/
def cross (j : Bool) (w W : PadicAlgCl p) :=
  if j then 2*second j w W + first j W else -first j W
def pivot (j : Bool) (w W : PadicAlgCl p) :=
  if j then -second j w W else second j w W
def chart (j : Bool) (w W : PadicAlgCl p) := cross j w W / pivot j w W

def activeC (p : ℕ) (j : Bool) (m : ℝ) :=
  m/2 + v₂ p - v₃ p + (if j then v₃ p/2 else -(v₃ p/2))

lemma chart_estimate {w W : PadicAlgCl p} {A L : ℝ}
    (hw : w^2+w+1=0) (ha : 2 ≤ A) (hl : 1 ≤ L)
    (h : JExact (W-1) A (A-L)) (j : Bool) :
    let s := A+(if j then v₃ p/2 else -(v₃ p/2))
    pivot j w W ≠ 0 ∧ JExact (chart j w W) s (s-L) := by
  obtain ⟨_,w2,rho,_,_⟩ := root_data hw
  have hn := v₃nn p
  have hp : v₃ p ≤ 1 := by unfold v₃; split <;> norm_num
  have b := (w2.mono (by linarith : 0-L ≤ _)).mul_loss h
  rw [zero_add] at b
  have r := rho.mono (by linarith : v₃ p/2-L ≤ _)
  cases j
  · have cp : pivot false w W = (w-w^2) - w^2*(W-1) := by
      simp [pivot,second]; ring
    have cc : cross false w W = W-1 := by simp [cross,first]
    have d : JExact (pivot false w W) (v₃ p/2) (v₃ p/2-L) := by
      rw [cp]
      exact (r.sub_of_lt b.bound (by linarith)).mono (le_min le_rfl (by linarith))
    refine ⟨d.val.ne,?_⟩
    rw [chart,cc]
    simpa [sub_eq_add_neg] using h.div_loss d
  · have cp : pivot true w W = 1-w^2*(W-1) := by
      simp only [pivot,second,ite_true]
      linear_combination -hw
    have cc : cross true w W = -(w-w^2)*(W-1) := by
      simp only [cross,second,first,ite_true]
      linear_combination (1+W)*hw
    have d : JExact (pivot true w W) 0 (0-L) := by
      rw [cp]
      exact (JExact.one.sub_of_lt b.bound (by linarith)).mono (le_min (by linarith) (by linarith))
    refine ⟨d.val.ne,?_⟩
    rw [chart,cc]
    simpa [add_comm] using (r.neg.mul_loss h).div_loss d

theorem active {w U Z : PadicAlgCl p} {m L : ℝ}
    (hw : w^2+w+1=0) (hm : 17/2 ≤ m) (hL : 1 ≤ L) (hu : L ≤ 3)
    (hz : JExact Z (m/2) (m/2-L)) (eq : U^3=(1+Z)/(1-Z)) (j : Bool) :
    ∃ W, (W=U ∨ W=w*U ∨ W=w^2*U) ∧ pivot j w W ≠ 0 ∧
      JExact (chart j w W) (activeC p j m) (activeC p j m-L) := by
  obtain ⟨W,rot,ew,near⟩ := select_branch hw hz.val hm eq
  have h := close_branch hm hL hu hz ew near
  have hp : v₃ p ≤ 1 := by unfold v₃; split <;> norm_num
  exact ⟨W,rot,chart_estimate hw (by linarith [v₂nn p]) hL h j⟩

end QuadraticFermat.Local
