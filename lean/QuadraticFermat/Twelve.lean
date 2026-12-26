import QuadraticFermat.Metric
import QuadraticFermat.Cover

noncomputable section
open Real Filter Matrix
open scoped Topology Matrix ComplexConjugate
namespace QuadraticFermat.Local

def orbit (x y z : ℂ) : Fin 6 → Fin 2 → ℂ :=
  ![![x,y],![x,z],![y,x],![y,z],![z,x],![z,y]]

def gram (A : Fin 6 → Fin 2 → ℂ) (i j : Fin 2) :=
  ∑ k, star (A k i) * A k j

structure Hexad where
  x : ℂ
  y : ℂ
  z : ℂ
  sum : x+y+z=0
  length : star x*x+star y*y+star z*z = (Real.sqrt 3:ℂ)

def Hexad.row (H : Hexad) := orbit H.x H.y H.z

lemma unit_gram (H : Hexad) (f : Fin 6 → ℂ) (hf : ∀ i, star (f i)*f i = 1) (i j : Fin 2) :
    gram (fun k l => f k * H.row k l) i j = gram H.row i j := by
  apply Finset.sum_congr rfl
  intro k _
  rw [star_mul]
  linear_combination (star (H.row k i) * H.row k j) * hf k

theorem hexad_gram (H : Hexad) (i j : Fin 2) :
    gram H.row i j = target i j / 2 := by
  have h := Cover.gram_cross H.sum
  have d := H.length
  simp at h d
  fin_cases i <;> fin_cases j <;>
    simp [gram,Hexad.row,orbit,Fin.sum_univ_succ,target] <;>
    first | linear_combination 2*d | linear_combination h - d

/-- Two permutation fibres with independent unit phases. The indexing
is by rows and allows the designated Galois orbit to have fewer than 12 points. -/
structure Completion (Y : Fin 12 → Fin 2 → ℂ) where
  perm : (Fin 6 ⊕ Fin 6) ≃ Fin 12
  left : Hexad
  right : Hexad
  a : Fin 6 → ℂ
  b : Fin 6 → ℂ
  ha : ∀ i, star (a i)*a i=1
  hb : ∀ i, star (b i)*b i=1
  l : ∀ i j, Y (perm (.inl i)) j = a i * left.row i j
  r : ∀ i j, Y (perm (.inr i)) j = b i * right.row i j

theorem Completion.gram_eq {Y : Fin 12 → Fin 2 → ℂ} (c : Completion Y) (i j : Fin 2) :
    (∑ k, star (Y k i)*Y k j) = target i j := by
  rw [← Equiv.sum_comp c.perm, Fintype.sum_sum_type]
  simp only [c.l,c.r]
  change gram (fun k l => c.a k * c.left.row k l) i j +
    gram (fun k l => c.b k * c.right.row k l) i j = _
  rw [unit_gram _ _ c.ha,unit_gram _ _ c.hb,hexad_gram,hexad_gram,add_halves]

def xi (A : Fin 12 → Fin 2 → ℂ) : M₂ :=
  Matrix.of fun i j => (1:M₂) i j + ∑ k, star (A k i)*A k j

theorem gram_limit {A : ℕ → Fin 12 → Fin 2 → ℂ} {b : ℕ → ℂ}
    (hb : Tendsto b atTop (𝓝 0)) {Y : Fin 12 → Fin 2 → ℂ} (C : Completion Y)
    (h : ∀ k i, Tendsto (fun n => b n * A n k i) atTop (𝓝 (Y k i))) :
    Approaches (fun n => (star (b n)*b n) • xi (A n)) := by
  intro i j
  have one := (hb.star.mul hb).mul_const ((1:M₂) i j)
  have two := tendsto_finsetSum Finset.univ (fun k _ => (h k i).star.mul (h k j))
  have both := one.add two
  rw [star_zero,zero_mul,zero_mul,zero_add,C.gram_eq] at both
  apply both.congr'
  filter_upwards with n
  simp only [Matrix.smul_apply,smul_eq_mul,xi,Matrix.of_apply,
    mul_add,Finset.mul_sum,star_mul]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  ring

end QuadraticFermat.Local
