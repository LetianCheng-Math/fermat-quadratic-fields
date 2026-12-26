import QuadraticFermat.Descent

namespace QuadraticFermat

variable (K : Type*) [Field K]

def AtExponent (n : ℕ) (P : K → K → Prop) : Prop :=
  ∀ x y : K, x ≠ 0 → y ≠ 0 → x^n + y^n = 1 → P x y

/-- These are the classical results used in the introduction. -/
structure ClassicalCases : Prop where
  four : AtExponent K 4 Quartic
  six : AtExponent K 6 (fun _ _ => False)
  nine : AtExponent K 9 (fun _ _ => False)
  primes : ∀ p ∈ [5, 7, 11, 13], AtExponent K p Sixth

def LargePrimes : Prop := ∀ p : ℕ, p.Prime → 17 ≤ p → AtExponent K p Sixth

variable {K}

/-- No factorisation oracle is needed to choose the exponent. -/
lemma exponent_split {n : ℕ} (hn : 4 ≤ n) :
    4 ∣ n ∨ 6 ∣ n ∨ 9 ∣ n ∨ ∃ p : ℕ, p.Prime ∧ 5 ≤ p ∧ p ∣ n := by
  by_cases h4 : 4 ∣ n
  · exact .inl h4
  by_cases h6 : 6 ∣ n
  · exact .inr (.inl h6)
  by_cases h9 : 9 ∣ n
  · exact .inr (.inr (.inl h9))
  right; right; right
  have get (m : ℕ) (hm : 1 < m) (hd : m ∣ n) (h₂ : ¬2 ∣ m) (h₃ : ¬3 ∣ m) :
      ∃ p : ℕ, p.Prime ∧ 5 ≤ p ∧ p ∣ n := by
    have hp := Nat.minFac_prime (by omega : m ≠ 1)
    have hd' := Nat.minFac_dvd m
    refine ⟨_, hp, ?_, dvd_trans hd' hd⟩
    have hp' := hp.two_le
    by_contra! lt
    generalize m.minFac = q at *
    interval_cases q <;> contradiction
  by_cases h₂ : 2 ∣ n
  · exact get (n/2) (by omega) (Nat.div_dvd_of_dvd h₂) (by omega) (by omega)
  by_cases h₃ : 3 ∣ n
  · exact get (n/3) (by omega) (Nat.div_dvd_of_dvd h₃) (by omega) (by omega)
  exact get n (by omega) (dvd_refl _) h₂ h₃

lemma lift_divisor {x y : K} {n d : ℕ} {P : K → K → Prop}
    (hx : x ≠ 0) (hy : y ≠ 0) (eq : x^n+y^n=1) (hd : d ∣ n)
    (h : AtExponent K d P) : P (x^(n/d)) (y^(n/d)) := by
  apply h _ _ (pow_ne_zero _ hx) (pow_ne_zero _ hy)
  rwa [← pow_mul, ← pow_mul, Nat.div_mul_cancel hd]

variable [CharZero K] [Algebra ℚ K] [Algebra.IsQuadraticExtension ℚ K]

/-- The reduction to the seven cited exponents and the large prime theorem. -/
theorem classification (old : ClassicalCases K) (large : LargePrimes K)
    {n : ℕ} (hn : 4 ≤ n) {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) :
    x^n + y^n = 1 ↔ Listed n x y := by
  refine ⟨fun eq => ?_, listed_solves⟩
  rcases exponent_split hn with h4|h6|h9|⟨p,hp,h5,hd⟩
  · have h := lift_divisor hx hy eq h4 old.four
    have hk := descend_quartic h
    exact Or.inl ⟨by omega, by simpa [hk] using h⟩
  · exact (lift_divisor hx hy eq h6 old.six).elim
  · exact (lift_divisor hx hy eq h9 old.nine).elim
  have h : AtExponent K p Sixth := by
    by_cases h17 : 17 ≤ p
    · exact large p hp h17
    apply old.primes
    interval_cases p <;> first | decide | exact absurd hp (by decide)
  have hk : n/p ≠ 0 := (Nat.div_pos (Nat.le_of_dvd (by omega) hd) hp.pos).ne'
  obtain ⟨hc,hs⟩ := descend_sixth hk (lift_divisor hx hy eq hd h)
  have hpc : p.Coprime 6 := hp.coprime_iff_not_dvd.mpr (by
    intro h
    have hl := Nat.le_of_dvd (by decide : 0 < 6) h
    interval_cases p <;> contradiction)
  exact Or.inr ⟨by simpa [Nat.div_mul_cancel hd] using hc.mul_left hpc,hs⟩

theorem projective (old : ClassicalCases K) (large : LargePrimes K)
    {n : ℕ} (hn : 4 ≤ n) {x y z : K} (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0) :
    x^n + y^n = z^n ↔ Listed n (x/z) (y/z) := by
  rw [← classification old large hn (div_ne_zero hx hz) (div_ne_zero hy hz),
    div_pow, div_pow, ← add_div, div_eq_iff (pow_ne_zero n hz), one_mul]

end QuadraticFermat
