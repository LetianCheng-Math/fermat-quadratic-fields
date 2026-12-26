import Mathlib.NumberTheory.Cyclotomic.PrimitiveRoots
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.RingTheory.Trace.Basic

/-! The exponent reduction over an arbitrary quadratic field. -/
namespace QuadraticFermat

variable {K : Type*} [Field K]

def Sixth (x y : K) : Prop := x + y = 1 ∧ x * y = 1

def Quartic (x y : K) : Prop :=
  ∃ u v : K, u + v = 1 ∧ u * v = 2 ∧ (x = u ∨ x = -u) ∧ (y = v ∨ y = -v)

def Listed (n : ℕ) (x y : K) : Prop :=
  (n = 4 ∧ Quartic x y) ∨ (n.Coprime 6 ∧ Sixth x y)

lemma Sixth.swap {x y : K} (h : Sixth x y) : Sixth y x := by
  exact ⟨(add_comm ..).trans h.1, (mul_comm ..).trans h.2⟩

lemma Sixth.cube {x y : K} (h : Sixth x y) : x^3 = -1 := by
  linear_combination (x^2+x) * h.1 - (x+1)*h.2

lemma Sixth.six {x y : K} (h : Sixth x y) : x^6 = 1 := by
  rw [show 6 = 3*2 by rfl, pow_mul, h.cube]
  norm_num

lemma Sixth.fifth {x y : K} (h : Sixth x y) : x^5 = y := by
  linear_combination y*h.six - x^5*h.2

lemma coprime_six {n : ℕ} : n.Coprime 6 ↔ n%6 = 1 ∨ n%6 = 5 := by
  rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_comm, Nat.gcd_rec]
  have hn := Nat.mod_lt n (by decide : 0 < 6)
  generalize n % 6 = r at *
  interval_cases r <;> decide

lemma Sixth.power {x y : K} (h : Sixth x y) {n : ℕ} (hn : n.Coprime 6) :
    Sixth (x^n) (y^n) := by
  have f (z : K) (hz : z^6 = 1) : z^n = z^(n%6) := by
    conv => lhs; rw [← Nat.mod_add_div n 6, pow_add, pow_mul, hz, one_pow, mul_one]
  rw [f x h.six, f y h.swap.six]
  rcases coprime_six.mp hn with e|e
  · simpa [e] using h
  · rw [e, h.fifth, h.swap.fifth]
    exact h.swap

theorem listed_solves {n : ℕ} {x y : K} (hl : Listed n x y) : x^n + y^n = 1 := by
  rcases hl with ⟨rfl,u,v,hs,hp,hx,hy⟩|⟨hn,h⟩
  · have h : u^4 + v^4 = 1 := by
      have h₁ : u^2 + v^2 = -3 := by linear_combination (u+v+1)*hs - 2*hp
      linear_combination (u^2+v^2-3)*h₁ - 2*(u*v+2)*hp
    rcases hx with rfl|rfl <;> rcases hy with rfl|rfl <;> (ring_nf at h ⊢; exact h)
  · exact (h.power hn).1

variable [CharZero K]

lemma Sixth.order {x y : K} (h : Sixth x y) : orderOf x = 6 := by
  have hd := orderOf_dvd_of_pow_eq_one h.six
  have pos : 0 < orderOf x := Nat.pos_of_dvd_of_pos hd (by decide)
  have hl := Nat.le_of_dvd (by decide : 0 < 6) hd
  have h3 : ¬ orderOf x ∣ 3 := by rw [orderOf_dvd_iff_pow_eq_one, h.cube]; norm_num
  have h2 : ¬ orderOf x ∣ 2 := by
    rw [orderOf_dvd_iff_pow_eq_one]
    intro hx
    have e : x = -1 := by simpa [pow_succ x 2, hx] using h.cube
    have f : y = -1 := by simpa [e, neg_eq_iff_eq_neg] using h.2
    have g := h.1
    norm_num [e,f] at g
  generalize orderOf x = r at *
  interval_cases r <;> first | rfl | contradiction

variable [Algebra ℚ K] [Algebra.IsQuadraticExtension ℚ K]

omit [CharZero K] in
lemma small_totient {x : K} (h : 0 < orderOf x) : (orderOf x).totient ≤ 2 := by
  have hd := (IsPrimitiveRoot.orderOf x).lcm_totient_le_finrank
    (IsPrimitiveRoot.orderOf x) (Polynomial.cyclotomic.irreducible_rat (Nat.lcm_pos h h))
  rw [Nat.lcm_self, Algebra.IsQuadraticExtension.finrank_eq_two] at hd
  exact hd

omit [CharZero K] in
lemma root_descent {x : K} {k : ℕ} (hk : k ≠ 0) (hx : orderOf (x^k) = 6) :
    orderOf x = 6 ∧ k.Coprime 6 := by
  have hd : 6 ∣ orderOf x := hx ▸ orderOf_pow_dvd (x := x) k
  have hpos : 0 < orderOf x := by
    rw [orderOf_pow' x hk] at hx
    by_contra! h
    simp [Nat.eq_zero_of_le_zero h] at hx
  have hl := Nat.le_of_dvd (Nat.totient_pos.mpr hpos) (Nat.totient_dvd_of_dvd hd)
  have eq := (Even.eq_of_totient_eq_totient hd (by decide)
    (le_antisymm hl (by rw [show Nat.totient 6 = 2 by decide]; exact small_totient hpos))).symm
  rw [orderOf_pow' x hk, eq] at hx
  refine ⟨eq, ?_⟩
  rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_comm]
  have e : 0 < Nat.gcd 6 k := Nat.gcd_pos_of_pos_left _ (by decide)
  exact le_antisymm (le_of_not_gt (fun gt => (Nat.div_lt_self (by decide : 0 < 6) gt).ne hx)) e

lemma descend_sixth {x y : K} {k : ℕ} (hk : k ≠ 0) (s : Sixth (x^k) (y^k)) :
    k.Coprime 6 ∧ Sixth x y := by
  obtain ⟨hx,hc⟩ := root_descent hk s.order
  have hy := (root_descent hk s.swap.order).1
  have e : (k*k)%6 = 1 := by
    rw [Nat.mul_mod]
    rcases coprime_six.mp hc with t|t <;> rw [t]
  have h := s.power hc
  rw [← pow_mul, ← pow_mul, ← pow_mod_orderOf x, ← pow_mod_orderOf y,
    hx, hy, e, pow_one, pow_one] at h
  exact ⟨hc,h⟩

/-- The norm calculation uses the quadratic characteristic equation, with no
assumption on the shape of the ring of integers. -/
theorem norm_two {u : K} (hq : u^2-u+2 = 0) : Algebra.norm ℚ u = 2 := by
  let a := Algebra.trace ℚ K u - 1
  let b := Algebra.norm ℚ u - 2
  have h := Algebra.IsQuadraticExtension.sq_sub_trace_smul_add_norm_eq_zero ℚ u
  rw [Algebra.smul_def] at h
  have he : algebraMap ℚ K b = algebraMap ℚ K a * u := by
    simp only [a,b,map_sub,map_one,map_ofNat]
    linear_combination h - hq
  have hr : b^2 - a*b + 2*a^2 = 0 := by
    apply (algebraMap ℚ K).injective
    rw [map_add, map_sub, map_mul, map_mul, map_pow, map_pow, map_ofNat, map_zero, he]
    linear_combination (algebraMap ℚ K a)^2 * hq
  have hb : b = 0 := by nlinarith [sq_nonneg (4*a-b), sq_nonneg b]
  exact sub_eq_zero.mp hb

lemma norm_quartic {x y : K} (h : Quartic x y) : Algebra.norm ℚ x = 2 := by
  obtain ⟨u,v,hs,hp,hx,_⟩ := h
  have hu := norm_two (u := u) (by linear_combination u*hs-hp)
  rcases hx with rfl | rfl
  · exact hu
  · rw [show -u = algebraMap ℚ K (-1) * u by simp, map_mul,
        Algebra.norm_algebraMap, Algebra.IsQuadraticExtension.finrank_eq_two, hu]
    norm_num

theorem descend_quartic {x y : K} {k : ℕ} (s : Quartic (x^k) (y^k)) : k = 1 := by
  have h := norm_quartic s
  rw [map_pow] at h
  have e := congrArg (padicValRat 2) h
  have e₂ : padicValRat 2 2 = 1 := by simpa using (padicValRat.self (p := 2) (by decide))
  rw [padicValRat.pow, e₂] at e
  have : (k : ℤ) = 1 := Int.eq_one_of_dvd_one (by omega) ⟨_,e.symm⟩
  omega

end QuadraticFermat
