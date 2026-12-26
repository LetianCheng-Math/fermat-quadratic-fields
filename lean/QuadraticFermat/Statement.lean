import QuadraticFermat.Reduction

namespace QuadraticFermat

def primes : List ℕ :=
  [17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113]

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
theorem primes_eq :
    ((List.range 127).filter (fun p => decide (17 ≤ p ∧ Nat.Prime p))) = primes := by
  decide +kernel

theorem mem_primes (p : ℕ) :
    p ∈ primes ↔ p.Prime ∧ 17 ≤ p ∧ p < 127 := by
  rw [← primes_eq, List.mem_filter,List.mem_range,decide_eq_true_eq]
  tauto

variable {K : Type*} [Field K] [CharZero K]

def signChoice (x u : K) : Prop := x = u ∨ x = -u

def Families (n : ℕ) (x y : K) : Prop :=
  (n = 4 ∧ ∃ d : K, d^2 = -7 ∧ signChoice x ((1+d)/2) ∧ signChoice y ((1-d)/2)) ∨
  (n.Coprime 6 ∧ ∃ d : K, d^2 = -3 ∧ x = (1+d)/2 ∧ y = (1-d)/2)

lemma roots {x y : K} (h : x+y=1) :
    (1+(x-y))/2=x ∧ (1-(x-y))/2=y := by
  constructor <;> field_simp <;> linear_combination -h

theorem listed_iff {n : ℕ} {x y : K} : Listed n x y ↔ Families n x y := by
  constructor
  · rintro (⟨hn,u,v,hs,hp,hx,hy⟩|⟨hn,hs,hp⟩)
    · refine .inl ⟨hn,u-v,?_,by rwa [(roots hs).1, signChoice],
        by rwa [(roots hs).2, signChoice]⟩
      linear_combination (u+v+1)*hs - 4*hp
    · exact .inr ⟨hn,x-y,by linear_combination (x+y+1)*hs-4*hp,
        (roots hs).1.symm,(roots hs).2.symm⟩
  · rintro (⟨hn,d,hd,hx,hy⟩|⟨hn,d,hd,hx,hy⟩)
    · refine .inl ⟨hn,(1+d)/2,(1-d)/2,by ring,?_,hx,hy⟩
      field_simp
      linear_combination -hd
    · refine .inr ⟨hn,?_⟩
      rw [hx,hy]
      refine ⟨by ring,?_⟩
      field_simp
      linear_combination -hd

theorem families_solve {n : ℕ} {x y : K} (h : Families n x y) : x^n + y^n = 1 :=
  listed_solves (listed_iff.mpr h)

variable [Algebra ℚ K] [Algebra.IsQuadraticExtension ℚ K]

/-- Both directions of the projective classification, conditional on the three
explicit inputs. No other results from the manuscript are postulated. -/
theorem main_reduction (old : ClassicalCases K)
    (construction : ArithmeticInput K) (finite : FiniteChecks)
    {n : ℕ} (hn : 4 ≤ n) {x y z : K} (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0) :
    x^n + y^n = z^n ↔ Families n (x/z) (y/z) :=
  (classification_reduction old construction finite hn hx hy hz).trans listed_iff

/-- This range needs neither the small exponents nor any finite search. -/
theorem large_prime_factor {L : Type*} [Field L] [NumberField L]
    [Algebra.IsQuadraticExtension ℚ L]
    (sp : OAI.NumberTheory.Beal.Spectral.SpectralInequality)
    {n p : ℕ} (hn : 0 < n) (hp : p.Prime) (big : 127 ≤ p) (hd : p ∣ n)
    {x y z : L} (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0) :
    x^n + y^n = z^n ↔ Families n (x/z) (y/z) := by
  have h : AtExponent L p Sixth :=
    prime_reduction (arithmetic_input sp) hp (by omega) (fun lt => (lt.not_ge big).elim)
  have eq : (x/z)^n + (y/z)^n = 1 ↔ x^n + y^n = z^n := by
    rw [div_pow,div_pow,← add_div,div_eq_iff (pow_ne_zero n hz),one_mul]
  rw [← eq]
  refine ⟨fun sol => listed_iff.mp (.inr ?_),families_solve⟩
  have hk : n/p ≠ 0 := (Nat.div_pos (Nat.le_of_dvd hn hd) hp.pos).ne'
  obtain ⟨hc,hs⟩ := descend_sixth hk
    (lift_divisor (div_ne_zero hx hz) (div_ne_zero hy hz) sol hd h)
  have hpc : p.Coprime 6 := hp.coprime_iff_not_dvd.mpr (fun h6 =>
    (show 6 < p by omega).not_ge (Nat.le_of_dvd (by decide) h6))
  exact ⟨by simpa [Nat.div_mul_cancel hd] using hc.mul_left hpc,hs⟩

/-- Projective classification with the lattice and height estimates discharged. -/
theorem global_reduction {L : Type*} [Field L] [NumberField L]
    [Algebra.IsQuadraticExtension ℚ L] (old : ClassicalCases L)
    (sp : OAI.NumberTheory.Beal.Spectral.SpectralInequality)
    (finite : FiniteChecks)
    {n : ℕ} (hn : 4 ≤ n) {x y z : L} (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0) :
    x^n + y^n = z^n ↔ Families n (x/z) (y/z) :=
  main_reduction old (arithmetic_input sp) finite hn hx hy hz

end QuadraticFermat
