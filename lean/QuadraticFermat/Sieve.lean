import Mathlib.FieldTheory.Finite.Extension
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.Trace.Basic
import Mathlib.NumberTheory.Cyclotomic.PrimitiveRoots
import Mathlib.Data.ZMod.Basic
open Polynomial

namespace QuadraticFermat

/-- The two checks made by the modular sieve on a residual polynomial. -/
def Certified (f : ℤ[X]) : Prop :=
  ∃ s : ℕ, s.Prime ∧ algebraMap ℤ (ZMod s) f.leadingCoeff ≠ 0 ∧
    IsCoprime (f.map (algebraMap ℤ (ZMod s))) (X^(s^2)-X)

theorem exclude_factor {f g : ℤ[X]} (hc : Certified f) (hg : g ∣ f)
    (hp : 0 < g.natDegree) (hl : g.natDegree ≤ 2) : False := by
  obtain ⟨s,hs,hc,hco⟩ := hc
  let : Fact s.Prime := ⟨hs⟩
  let φ := algebraMap ℤ (ZMod s)
  have he : φ g.leadingCoeff ≠ 0 := by
    obtain ⟨q,h⟩ := hg
    intro hz
    apply hc
    rw [h,leadingCoeff_mul,map_mul,hz,zero_mul]
  have hdeg := natDegree_map_of_leadingCoeff_ne_zero φ he
  have nz : g.map φ ≠ 0 := by
    intro e
    rw [e,natDegree_zero] at hdeg
    omega
  have nu : ¬IsUnit (g.map φ) := fun h => hp.ne (by
    rw [← hdeg,natDegree_eq_zero_of_isUnit h])
  obtain ⟨r,hi,hr⟩ := WfDvdMonoid.exists_irreducible_factor nu nz
  have hrle := natDegree_le_of_dvd hr nz
  have hrpos := hi.natDegree_pos
  have hd : r.natDegree ∣ 2 := by
    have e : r.natDegree = 1 ∨ r.natDegree = 2 := by omega
    rcases e with h|h <;> simp [h]
  have hX := hi.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X.mp hd
  rw [Nat.card_zmod] at hX
  have hf : r ∣ f.map φ := hr.trans (Polynomial.map_dvd φ hg)
  obtain ⟨u,v,hu⟩ := hco
  exact hi.not_isUnit (isUnit_of_dvd_one (hu ▸
    (show r ∣ u * f.map φ + v * (X^(s^2)-X) from
      dvd_add (dvd_mul_of_dvd_right hf _) (dvd_mul_of_dvd_right hX _))))

variable {K : Type*} [Field K] [CharZero K]

omit [CharZero K] in
private lemma vanishing_factor (x : K) {f : ℤ[X]} (hf : f ≠ 0) (hx : aeval x f = 0) :
    ∃ g : ℤ[X], Irreducible g ∧ g ∣ f ∧ aeval x g = 0 := by
  induction f using WfDvdMonoid.induction_on_irreducible with
  | zero => contradiction
  | unit u hu => exact ((hu.map (aeval x)).ne_zero hx).elim
  | mul a i ha hi ih =>
    rw [map_mul, mul_eq_zero] at hx
    rcases hx with h|h
    · exact ⟨i,hi,dvd_mul_right ..,h⟩
    obtain ⟨g,hir,hd,hg⟩ := ih ha h
    exact ⟨g,hir,dvd_mul_of_dvd_right hd i,hg⟩

variable [Algebra ℚ K] [Algebra.IsQuadraticExtension ℚ K]

/-- One successful modular certificate excludes all roots in every quadratic
field, even when the reduced quadratic splits or has a repeated root. -/
theorem sieve_sound {f : ℤ[X]} (hc : Certified f) (x : K) : aeval x f ≠ 0 := by
  intro hx
  have hf : f ≠ 0 := by
    rintro rfl
    obtain ⟨s,_,h,_⟩ := hc
    simp at h
  obtain ⟨g,hi,hd,hg⟩ := vanishing_factor x hf hx
  have hp : g.natDegree ≠ 0 := by
    intro hn
    have e := eq_C_of_natDegree_eq_zero hn
    rw [e, aeval_C] at hg
    have hz : g.coeff 0 = 0 := by simpa using hg
    exact hi.ne_zero (by rw [e,hz,map_zero])
  have hir : Irreducible (g.map (algebraMap ℤ ℚ)) :=
    ((hi.isPrimitive hp).irreducible_iff_irreducible_map_fraction_map).mp hi
  have hxg : minpoly ℚ x ∣ g.map (algebraMap ℤ ℚ) :=
    minpoly.dvd ℚ x (by rwa [aeval_map_algebraMap])
  have hint := Algebra.IsIntegral.isIntegral (R := ℚ) x
  have hr := (minpoly.irreducible hint).associated_of_dvd hir hxg
  have hle := natDegree_le_of_dvd hr.dvd' (minpoly.ne_zero hint)
  rw [natDegree_map_eq_of_injective (IsFractionRing.injective ℤ ℚ)] at hle
  apply exclude_factor hc hd (Nat.pos_of_ne_zero hp)
  exact hle.trans ((minpoly.natDegree_le (A:=ℚ) x).trans_eq
    (Algebra.IsQuadraticExtension.finrank_eq_two ℚ K))

end QuadraticFermat
