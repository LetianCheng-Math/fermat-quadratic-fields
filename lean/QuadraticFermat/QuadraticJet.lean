import OAI.NumberTheory.Beal.Jets.Cast
import Mathlib.RingTheory.Trace.Basic
import Mathlib.Tactic.LinearCombination

/-! Quadratic jet estimates in the actual p-adic algebraic closure.
The proofs use the two error bounds on an arbitrary jet. -/
noncomputable section
open OAI.NumberTheory.Beal
namespace QuadraticFermat.Local

variable {p : ℕ} [Fact p.Prime] {x y : PadicAlgCl p} {a b d e : ℝ}

def v₂ (p : ℕ) : ℝ := if p = 2 then 1 else 0
def v₃ (p : ℕ) : ℝ := if p = 3 then 1 else 0

lemma two : VExact p (2 : PadicAlgCl p) (v₂ p) := by
  simpa [v₂] using VExact.prime (p:=p) Nat.prime_two

lemma three : VExact p (3 : PadicAlgCl p) (v₃ p) := by
  simpa [v₃] using VExact.prime (p:=p) Nat.prime_three

lemma v₂nn (p : ℕ) : 0 ≤ v₂ p := by unfold v₂; split <;> norm_num
lemma v₃nn (p : ℕ) : 0 ≤ v₃ p := by unfold v₃; split <;> norm_num

lemma jet_weaken (h : JExact x a d) (ha : a = b) (he : e ≤ d) : JExact x b e :=
  ha ▸ h.mono he

lemma rational (q : ℚ) (h : VBound p (q : PadicAlgCl p) a) :
    JBound (q : PadicAlgCl p) a (a-1) := by
  by_cases z : q = 0
  · rw [z,Rat.cast_zero]; exact JBound.zero
  have j := JExact.ratCast (p:=p) z
  have := j.val.bound_iff.mp h
  exact j.bound.mono this (by linarith)

/-- Differentiate x² − T x + N to precision min(2a,a+t).
Only the derivative of the polynomial is divided out. -/
lemma quadratic_step {T N : PadicAlgCl p} {t l : ℝ}
    (hx : VBound p x a) (ht : JBound T t (t-l)) (hn : JBound N (a+t) (a+t-l))
    (eq : x^2 - T*x + N = 0) (hD : VExact p (2*x-T) b)
    (hta : t ≤ a) (hl : 0 ≤ l) :
    JBound x a (a+t-l-b) := by
  refine ⟨hx,fun j => ?_⟩
  have u := j.proxy hx
  have q := (u.pow 2).mono (show a+t ≤ (↑(2:ℕ):ℝ)*a by push_cast; linarith)
  have z := ((j.proxy ht.val).mul u).mono (show a+t ≤ t+a by linarith)
  have f := (q.sub z).add (j.proxy hn.val)
  rw [eq] at f
  have h := (f.der_iff (show a+t-l ≤ a+t by linarith)).mp
    (by rw [j.D_zero]; exact VBound.zero)
  have mt := hx.coe.mul (ht.der j)
  rw [← add_sub_assoc] at mt
  apply hD.coe.cancel_left
  rw [show b+(a+t-l-b) = a+t-l by ring]
  apply ((h.add mt).sub (hn.der j)).congr
  simp only [PadicComplex.coe_eq, map_sub, map_mul, map_ofNat]
  norm_num
  ring

/-- No continuity of the jet is needed. This works for any root of a monic
quadratic over ℚ, with arbitrary denominators. -/
theorem quadratic (hx : VExact p x a) (T N : ℚ)
    (eq : x^2 - (T:PadicAlgCl p)*x + (N:PadicAlgCl p) = 0) :
    JExact x a (a-(1+v₂ p)) := by
  let D := 2*x-(T:PadicAlgCl p)
  have h2 := two (p:=p)
  have hn := v₂nn p
  have h2x : VExact p (2*x) (a+v₂ p) := by rw [add_comm]; exact h2.mul hx
  by_cases close : VBound p D (a+v₂ p)
  · have ht : VBound p (T : PadicAlgCl p) (a+v₂ p) :=
      (h2x.bound.sub close).congr (by unfold D; ring)
    have hD : JBound D (a+v₂ p) (a+v₂ p-1-v₂ p) := by
      by_cases z : D = 0
      · rw [z]; exact JBound.zero
      obtain ⟨r,hr⟩ := VExact.exists (p:=p) z
      have low := hr.bound_iff.mp close
      have he : D^2 = ((T^2-4*N : ℚ) : PadicAlgCl p) := by
        unfold D
        push_cast
        linear_combination 4*eq
      have sq := hr.pow 2
      rw [he] at sq
      have js := (rational _ sq.bound).exact sq
      rw [← he] at js
      have H := js.of_pow (by simpa using h2 : VExact p ((2:ℕ):PadicAlgCl p) (v₂ p))
      push_cast at H
      exact H.bound.mono (by linarith) (by linarith)
    have hsum := hD.add ((rational T ht).mono le_rfl (by linarith))
    have htwo : JExact (2 : PadicAlgCl p) (v₂ p) 0 :=
      (by simpa using JBound.natCast (p:=p) 2 : JBound (2 : PadicAlgCl p) 0 0).exact h2
    have hdiv := hsum.div htwo
    rw [show (D+(T : PadicAlgCl p))/2=x by unfold D; ring] at hdiv
    exact (hdiv.exact hx).mono (le_min (by linarith) (by linarith))
  · obtain ⟨r,hr⟩ := VExact.exists (p:=p) (x:=D)
      (by intro h; apply close; rw [h]; exact VBound.zero)
    have lt : r < a+v₂ p := lt_of_not_ge (fun h => close (hr.bound.mono h))
    let t := min a r
    have ta : t ≤ a := min_le_left ..
    have tr : t ≤ r := min_le_right ..
    have ht : VBound p (T : PadicAlgCl p) t :=
      ((h2x.bound.mono (by linarith : t ≤ _)).sub (hr.bound.mono tr)).congr (by unfold D; ring)
    have hN : VBound p (N : PadicAlgCl p) (a+t) :=
      (hx.bound.mul (ht.sub (hx.bound.mono ta))).congr (by linear_combination eq)
    have step := quadratic_step hx.bound (rational T ht) (rational N hN) eq hr ta (by norm_num)
    apply (step.exact hx).mono
    unfold t
    rcases le_total a r with h|h
    · rw [min_eq_left h]; linarith
    · rw [min_eq_right h]; linarith

theorem embedded {K : Type*} [Field K] [Algebra ℚ K] [Algebra.IsQuadraticExtension ℚ K]
    (σ : K →+* PadicAlgCl p) (z : K) (hz : VExact p (σ z) a) :
    JExact (σ z) a (a-(1+v₂ p)) := by
  apply quadratic hz (Algebra.trace ℚ K z) (Algebra.norm ℚ z)
  have h := Algebra.IsQuadraticExtension.sq_sub_trace_smul_add_norm_eq_zero ℚ z
  rw [Algebra.smul_def] at h
  simpa using congrArg σ h

end QuadraticFermat.Local
