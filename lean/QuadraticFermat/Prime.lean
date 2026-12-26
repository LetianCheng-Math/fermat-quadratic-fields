import QuadraticFermat.Descent
import QuadraticFermat.Sieve

open Polynomial
namespace QuadraticFermat

variable {K : Type*} [Field K] [CharZero K] [Algebra ℚ K] [Algebra.IsQuadraticExtension ℚ K]
variable {p : ℕ}

omit [CharZero K] in
theorem pow_injective (hp : p.Prime) (h5 : 5 ≤ p) : Function.Injective (fun x : K => x^p) := by
  intro x y eq
  change x^p = y^p at eq
  by_cases hy : y = 0
  · rw [hy, zero_pow hp.ne_zero] at eq
    exact (eq_zero_of_pow_eq_zero eq).trans hy.symm
  have ht : (x/y)^p = 1 := by rw [div_pow,eq,div_self (pow_ne_zero p hy)]
  have hd := orderOf_dvd_of_pow_eq_one ht
  rcases (Nat.dvd_prime hp).mp hd with h|h
  · have e := pow_orderOf_eq_one (x/y)
    rw [h,pow_one,div_eq_one_iff_eq hy] at e
    exact e
  have b := small_totient (h.symm ▸ hp.pos : 0 < orderOf (x/y))
  rw [h, Nat.totient_prime hp] at b
  omega

def Symmetric (x y z : K) : Prop :=
  x+y+z = 0 ∧ x*y = z^2 ∧ y*z = x^2 ∧ z*x = y^2

omit [CharZero K] [Algebra ℚ K] [Algebra.IsQuadraticExtension ℚ K] in
lemma Symmetric.swap {x y z : K} (h : Symmetric x y z) : Symmetric y x z := by
  exact ⟨by rw [add_comm y x,h.1],by rw [mul_comm,h.2.1],
    by rw [mul_comm,h.2.2.2],by rw [mul_comm,h.2.2.1]⟩

omit [CharZero K] [Algebra ℚ K] [Algebra.IsQuadraticExtension ℚ K] in
lemma Symmetric.rotate {x y z : K} (h : Symmetric x y z) : Symmetric y z x := by
  exact ⟨by linear_combination h.1,h.2.2.1,h.2.2.2,h.2.1⟩

theorem cube_pair (hp : p.Prime) (h5 : 5 ≤ p) {u v : K}
    (hu : u^2+u+1 = 0) (he : u^p+1+v^p=0) : v = u^2 := by
  have h3 : u^3 = 1 := by linear_combination (u-1)*hu
  have h3p : (u^p)^3 = 1 := by rw [← pow_mul,mul_comm p,pow_mul,h3,one_pow]
  have hne : u^p ≠ 1 := by
    intro e
    have hu1 : u = 1 := pow_injective hp h5 (by simpa using e)
    norm_num [hu1] at hu
  have hφ : (u^p)^2 + u^p + 1 = 0 := by
    apply (mul_eq_zero.mp (show (u^p-1)*((u^p)^2+u^p+1) = 0 by
      linear_combination h3p)).resolve_left (sub_ne_zero.mpr hne)
  apply pow_injective hp h5
  change v^p = (u^2)^p
  rw [← pow_mul,mul_comm 2,pow_mul]
  linear_combination he - hφ

/-- The line polynomial before removing the obvious factors. -/
noncomputable def linePoly (p : ℕ) (a b c : ℤ) : ℤ[X] :=
  C c ^ p * (X^p + 1) - (C a * X + C b)^p

/-- Any exact removal of these factors suffices. Multiplicities need not be trusted. -/
def LineCheck (p : ℕ) (a b c : ℤ) : Prop :=
  ∃ (f : ℤ[X]) (i j k : ℕ),
    linePoly p a b c = X^i*(X+1)^j*(X^2+X+1)^k*f ∧ Certified f

theorem line_forces_cube (hp : p.Prime) (h5 : 5 ≤ p) {a b c : ℤ} (h : LineCheck p a b c)
    {u v : K} (hu : u ≠ 0) (hv : v ≠ 0)
    (eq : u^p+1+v^p=0) (line : (a:K)*u+b+c*v=0) : u^2+u+1=0 := by
  have odd := hp.odd_of_ne_two (by omega)
  have hu' : u+1 ≠ 0 := by
    intro e
    rw [show u = -1 by linear_combination e, odd.neg_pow, one_pow] at eq
    exact (pow_ne_zero p hv) (by linear_combination eq)
  have root : aeval u (linePoly p a b c) = 0 := by
    simp only [linePoly,map_sub,map_mul,map_add,map_pow,map_one,aeval_C,aeval_X]
    change (c:K)^p*(u^p+1) - ((a:K)*u+b)^p = 0
    rw [show (a:K)*u+b = -(c*v) by linear_combination line, odd.neg_pow, mul_pow]
    linear_combination (c:K)^p*eq
  obtain ⟨f,i,j,k,fac,hc⟩ := h
  rw [fac] at root
  simp only [map_mul,map_pow,map_add,aeval_X,map_one] at root
  by_contra hne
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero _ hu) (pow_ne_zero _ hu'))
    (pow_ne_zero _ hne)) (sieve_sound hc u) root

theorem line_classifies (hp : p.Prime) (h5 : 5 ≤ p) {a b c : ℤ} (h : LineCheck p a b c)
    {x y z : K} (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0)
    (eq : x^p+y^p+z^p=0) (line : (a:K)*x+b*y+c*z=0) : Symmetric x y z := by
  have e : (x/y)^p + 1 + (z/y)^p = 0 := by
    rw [div_pow,div_pow]
    field_simp
    linear_combination eq
  have l : (a:K)*(x/y)+b+c*(z/y)=0 := by
    field_simp
    linear_combination line
  have hu := line_forces_cube hp h5 h (div_ne_zero hx hy) (div_ne_zero hz hy) e l
  have hv := cube_pair hp h5 hu e
  have hxy : x^2+x*y+y^2=0 := by
    field_simp at hu
    linear_combination hu
  have hyz : y*z=x^2 := by
    field_simp at hv
    linear_combination hv
  have hs : x+y+z=0 := by
    apply (mul_eq_zero.mp (show y*(x+y+z) = 0 by linear_combination hyz+hxy)).resolve_left hy
  exact ⟨hs,by linear_combination (x+y-z)*hs - hxy,hyz,
    by linear_combination x*hs-hxy⟩

end QuadraticFermat
