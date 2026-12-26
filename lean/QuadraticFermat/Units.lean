import QuadraticFermat.Prime
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.NumberTheory.FLT.Basic

namespace QuadraticFermat

variable {K : Type*} [Field K] [Algebra ℚ K] [Algebra.IsQuadraticExtension ℚ K]
open Algebra

lemma tr_one : trace ℚ K 1 = 2 := by
  simpa [Algebra.IsQuadraticExtension.finrank_eq_two] using
    (trace_algebraMap (R:=ℚ) (S:=K) 1)

lemma char_eq (x : K) :
    x^2 - algebraMap ℚ K (trace ℚ K x)*x + algebraMap ℚ K (norm ℚ x) = 0 := by
  simpa only [smul_def] using IsQuadraticExtension.sq_sub_trace_smul_add_norm_eq_zero ℚ x

lemma trace_sum {x y : K} (h : x+y=1) :
    trace ℚ K x = 1 + norm ℚ x - norm ℚ y := by
  have e : trace ℚ K y = 2 - trace ℚ K x := by
    rw [show y = 1-x by linear_combination h,map_sub,tr_one]
  have f := char_eq y
  rw [e, map_sub, map_ofNat, show y = 1-x by linear_combination h] at f
  apply (algebraMap ℚ K).injective
  rw [map_sub,map_add,map_one]
  rw [show y = 1-x by linear_combination h]
  linear_combination f - (char_eq x)

lemma trace_recurrence (x : K) (hn : norm ℚ x = -1) (n : ℕ) :
    trace ℚ K (x^(n+2)) =
      trace ℚ K x * trace ℚ K (x^(n+1)) + trace ℚ K (x^n) := by
  have h := char_eq x
  rw [hn,map_neg,map_one] at h
  have e : x^(n+2) = (trace ℚ K x) • (x^(n+1)) + x^n := by
    rw [smul_def]
    linear_combination x^n * h
  rw [e,map_add,map_smul,smul_eq_mul]

private lemma growing {x : K} (hx : norm ℚ x = -1) (ht : 1 ≤ trace ℚ K x) (n : ℕ) :
    1 ≤ trace ℚ K (x^n) ∧ 1 ≤ trace ℚ K (x^(n+1)) := by
  induction n with
  | zero => simpa [tr_one] using ht
  | succ n ih =>
    refine ⟨ih.2,?_⟩
    rw [trace_recurrence x hx n]
    nlinarith [ih.1,ih.2]

private lemma large_trace {x : K} (hx : norm ℚ x = -1) (ht : 1 ≤ trace ℚ K x)
    {p : ℕ} (hp : 2 ≤ p) : 1 < trace ℚ K (x^p) := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le hp
  rw [add_comm 2 n,trace_recurrence x hx]
  have h := growing hx ht n
  nlinarith [h.1,h.2]

variable [CharZero K]

lemma norm_sign {x : K} (hi : IsIntegral ℤ x) {p : ℕ} (hp : 2 ≤ p) (ho : Odd p)
    (hx : norm ℚ x = 1 ∨ norm ℚ x = -1)
    (hy : norm ℚ (1-x^p) = 1 ∨ norm ℚ (1-x^p) = -1) :
    norm ℚ x = 1 := by
  rcases hx with h|h
  · exact h
  have tr := trace_sum (x:=x^p) (y:=1-x^p) (by ring)
  rw [map_pow (norm ℚ),h,ho.neg_pow,one_pow] at tr
  have neq : trace ℚ K (x^p) ≠ 0 := by rcases hy with e|e <;> linarith
  obtain ⟨z,hz⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral
    (Algebra.isIntegral_trace (L:=ℚ) hi)
  have ht : (z : ℚ) = trace ℚ K x := by simpa using hz
  rcases lt_trichotomy z 0 with neg|zero|pos
  · have H : norm ℚ (-x) = -1 := by
      rw [show -x = algebraMap ℚ K (-1)*x by simp,map_mul,Algebra.norm_algebraMap,
        IsQuadraticExtension.finrank_eq_two,h]
      norm_num
    have he := large_trace H (by
      rw [map_neg,← ht]
      exact_mod_cast (show 1 ≤ -z by omega)) hp
    rw [ho.neg_pow,map_neg] at he
    rcases hy with e|e <;> linarith
  · have ht0 : trace ℚ K x = 0 := by rw [← ht,zero]; simp
    have d := char_eq x
    rw [ht0,h,map_zero,map_neg,map_one] at d
    have h2 : x^2 = 1 := by linear_combination d
    obtain ⟨k,hk⟩ := ho
    rw [hk,pow_succ,pow_mul,h2,one_pow,one_mul,ht0] at neq
    contradiction
  · have he := large_trace h (by rw [← ht]; exact_mod_cast (show 1 ≤ z by omega)) hp
    rcases hy with e|e <;> linarith

/-- The unit case in both real and imaginary quadratic fields follows from
the same trace recurrence. Only integrality and the two norm signs are used. -/
theorem unit_case {x y : K} (ix : IsIntegral ℤ x) (iy : IsIntegral ℤ y)
    (nx : norm ℚ x = 1 ∨ norm ℚ x = -1) (ny : norm ℚ y = 1 ∨ norm ℚ y = -1)
    {p : ℕ} (hp : 2 ≤ p) (ho : Odd p) (eq : x^p+y^p=1) : Sixth x y := by
  have hx := norm_sign ix hp ho nx (by
    rw [show 1-x^p=y^p by linear_combination -eq,map_pow (norm ℚ)]
    rcases ny with h|h <;> simp [h,ho.neg_pow])
  have hy := norm_sign iy hp ho ny (by
    rw [show 1-y^p=x^p by linear_combination -eq,map_pow (norm ℚ)]
    rcases nx with h|h <;> simp [h,ho.neg_pow])
  have ht := trace_sum eq
  rw [map_pow (norm ℚ),map_pow (norm ℚ),hx,hy,one_pow] at ht
  have he := char_eq (x^p)
  rw [ht,show (1:ℚ)+1-1=1 by norm_num,map_one,map_pow (norm ℚ),hx,one_pow,map_one] at he
  exact (descend_sixth (by omega : p ≠ 0) (x:=x) (y:=y)
    ⟨eq, by linear_combination x^p*eq - he⟩).2


omit [CharZero K] in
/-- If an odd prime power is rational then the element already is. -/
theorem rational_power {x : K} {p : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) (hx : x ≠ 0)
    {a : ℚ} (he : x^p = algebraMap ℚ K a) : ∃ q : ℚ, x = algebraMap ℚ K q := by
  have ha : a ≠ 0 := by
    intro e
    rw [e,map_zero] at he
    exact (pow_ne_zero _ hx) he
  have hn := congrArg (norm ℚ) he
  rw [map_pow (norm ℚ),Algebra.norm_algebraMap,IsQuadraticExtension.finrank_eq_two] at hn
  obtain ⟨k,hk⟩ := hp.odd_of_ne_two (by omega)
  refine ⟨norm ℚ x ^ (k+1) / a, pow_injective hp h5 ?_⟩
  change x^p = (algebraMap ℚ K _)^p
  rw [he,← map_pow,div_pow,← pow_mul,mul_comm (k+1),pow_mul,hn,← pow_mul,
    show 2*(k+1) = p+1 by omega,pow_succ,mul_comm, mul_div_cancel_right₀ _ (pow_ne_zero _ ha)]

omit [CharZero K] in
/-- The rational Fermat theorem is an explicit input only here. -/
theorem no_rational_coordinate {p : ℕ} (hp : p.Prime) (h5 : 5 ≤ p)
    (flt : FermatLastTheoremWith ℚ p)
    {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) (eq : x^p+y^p=1)
    (a : ℚ) : x ≠ algebraMap ℚ K a := by
  intro h
  have e : y^p = algebraMap ℚ K (1-a^p) := by
    rw [map_sub,map_one,map_pow,← h]
    linear_combination eq
  obtain ⟨b,hb⟩ := rational_power hp h5 hy e
  apply flt a b 1 (by rintro rfl; simp [h] at hx) (by rintro rfl; simp [hb] at hy) one_ne_zero
  apply (algebraMap ℚ K).injective
  rw [map_add,map_pow,map_pow,one_pow,map_one,← h,← hb,eq]

end QuadraticFermat
