import Std

namespace QuadraticFermat

def limit (p : Nat) : Nat :=
  if 83 ≤ p then 2 else if 61 ≤ p then 4 else if 41 ≤ p then 8 else
  if 29 ≤ p then 16 else if 23 ≤ p then 32 else if 19 ≤ p then 65 else 110

end QuadraticFermat
