import QuadraticFermat.Prime
import QuadraticFermat.Cutoffs

namespace QuadraticFermat
/-- Coefficients as enumerated in the CSV. The c coefficient is positive.
If a = c and b = -c, exchange the first two coordinates. -/
def Ordered (a b : ℤ) (c : ℕ) : Prop :=
  1 ≤ a.natAbs ∧ a.natAbs ≤ b.natAbs ∧ b.natAbs ≤ c ∧
    Nat.gcd (Nat.gcd a.natAbs b.natAbs) c = 1 ∧ (a = (c:ℤ) → b = a)

/-- This finite claim remains a hypothesis of the kernel-checked reduction.
The executable replay is a separate computation. -/
def FiniteChecks : Prop :=
  ∀ p : ℕ, p.Prime → 17 ≤ p → p < 127 → ∀ (a b : ℤ) (c : ℕ),
    Ordered a b c → c ≤ limit p → LineCheck p a b c

variable {K : Type*} [Field K]

def OnLine (a b c : ℤ) (x y z : K) := (a:K)*x + b*y + c*z = 0

def PermutedLine (a b c : ℤ) (x y z : K) :=
  OnLine a b c x y z ∨ OnLine a b c y z x ∨ OnLine a b c z x y ∨
  OnLine a b c y x z ∨ OnLine a b c x z y ∨ OnLine a b c z y x

def IntegralUnit (x : K) [Algebra ℚ K] : Prop :=
  IsIntegral ℤ x ∧ (Algebra.norm ℚ x = 1 ∨ Algebra.norm ℚ x = -1)

end QuadraticFermat
