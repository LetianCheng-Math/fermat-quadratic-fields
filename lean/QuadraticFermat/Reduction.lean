import QuadraticFermat.Rational
import QuadraticFermat.Classification
import QuadraticFermat.Units
import QuadraticFermat.Line

namespace QuadraticFermat
open Real

variable {K : Type*} [Field K]

/-- Interface between the constructions and the numerical cutoffs. -/
def ArithmeticInput (K : Type*) [Field K] [Algebra ℚ K]
    [Algebra.IsQuadraticExtension ℚ K] : Prop :=
  ∀ p : ℕ, p.Prime → 17 ≤ p → ∀ x y : K, x ≠ 0 → y ≠ 0 → x^p+y^p=1 →
    ¬ (IntegralUnit x ∧ IntegralUnit y) →
    ∃ (a b : ℤ) (c : ℕ) (h D : ℝ), Ordered a b c ∧ PermutedLine a b c x y (-1) ∧
      (∃ q : ℕ, 2 ≤ q ∧ (q:ℝ) ≤ exp (2*h)) ∧ log 3 ≤ D ∧ Nonempty (LatticeData c h D) ∧ Nonempty (GlobalData K p h D)

theorem arithmetic_input {L : Type*} [Field L] [NumberField L]
    [Algebra.IsQuadraticExtension ℚ L]
    (sp : OAI.NumberTheory.Beal.Spectral.SpectralInequality) : ArithmeticInput L := by
  intro p hp h17 x y hx hy he hu
  let σ := Arithmetic.embeddings L
  obtain ⟨a,b,c,ord,line,lattice⟩ :=
    Arithmetic.conjugate_line σ hp (by omega)
      (Arithmetic.rational_fermat sp (hp.odd_of_ne_two (by omega)) h17) hx hy he
  exact ⟨a,b,c,Arithmetic.ht σ x y,Arithmetic.D L,ord,line,Arithmetic.height_index σ hx hy hu,
    Arithmetic.discr_lower L,lattice,Arithmetic.global_data sp (hp.odd_of_ne_two (by omega)) h17 hx hy he⟩

variable [CharZero K] [Algebra ℚ K] [Algebra.IsQuadraticExtension ℚ K]

theorem permuted_line_classifies {p : ℕ} (hp : p.Prime) (h5 : 5 ≤ p)
    {a b c : ℤ} (check : LineCheck p a b c)
    {x y z : K} (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0)
    (eq : x^p+y^p+z^p = 0) (line : PermutedLine a b c x y z) : Symmetric x y z := by
  rcases line with l|l|l|l|l|l
  · exact line_classifies hp h5 check hx hy hz eq l
  · exact (line_classifies hp h5 check hy hz hx (by linear_combination eq) l).rotate.rotate
  · exact (line_classifies hp h5 check hz hx hy (by linear_combination eq) l).rotate
  · exact (line_classifies hp h5 check hy hx hz (by linear_combination eq) l).swap
  · exact (line_classifies hp h5 check hx hz hy (by linear_combination eq) l).rotate.rotate.swap
  · exact (line_classifies hp h5 check hz hy hx (by linear_combination eq) l).rotate.swap

theorem prime_reduction (construction : ArithmeticInput K)
    {p : ℕ} (hp : p.Prime) (h17 : 17 ≤ p)
    (finite : p < 127 → ∀ (a b : ℤ) (c : ℕ),
      Ordered a b c → c ≤ limit p → LineCheck p a b c) : AtExponent K p Sixth := by
  intro x y hx hy he
  by_contra hbad
  have hu : ¬ (IntegralUnit x ∧ IntegralUnit y) := by
    rintro ⟨⟨ix,nx⟩,⟨iy,ny⟩⟩
    exact hbad (unit_case ix iy nx ny (by omega) (hp.odd_of_ne_two (by omega)) he)
  obtain ⟨a,b,c,h,D,ord,line,⟨q,hq,hqe⟩,hd,⟨lattice⟩,⟨t⟩⟩ :=
    construction p hp h17 x y hx hy he hu
  have hs : log 2 / 2 ≤ h := by
    have hq' : (2:ℝ) ≤ q := by exact_mod_cast hq
    have hh := Real.log_le_log (by norm_num) (hq'.trans hqe)
    rw [Real.log_exp] at hh
    linarith
  have hc : 1 ≤ c := ord.1.trans (ord.2.1.trans ord.2.2.1)
  have hL := determinant_estimate lattice hc
  obtain ⟨pmax,cmax⟩ := comparison_cutoffs h17 hc hs hd hL t.comparison
  have check := finite pmax a b c ord cmax
  have eq : x^p + y^p + (-1:K)^p = 0 := by
    rw [he,(hp.odd_of_ne_two (by omega)).neg_pow,one_pow,add_neg_cancel]
  have sol := permuted_line_classifies hp (by omega) check hx hy (by simp) eq line
  exact hbad ⟨by linear_combination sol.1, by simpa using sol.2.1⟩

theorem large_prime_reduction (construction : ArithmeticInput K) (finite : FiniteChecks) :
    LargePrimes K := fun p hp h17 => prime_reduction construction hp h17 (finite p hp h17)

/-- Conditional end-to-end reduction. Each remaining obligation is explicit. -/
theorem classification_reduction (old : ClassicalCases K)
    (construction : ArithmeticInput K) (finite : FiniteChecks)
    {n : ℕ} (hn : 4 ≤ n) {x y z : K} (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0) :
    x^n + y^n = z^n ↔ Listed n (x/z) (y/z) :=
  projective old (large_prime_reduction construction finite) hn hx hy hz

end QuadraticFermat
