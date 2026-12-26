import QuadraticFermat.Weak

noncomputable section
open Real Filter NumberField QuadraticFermat.Local
open scoped Topology BigOperators
namespace QuadraticFermat.Arithmetic
variable {E : Type} [Field E] [NumberField E]

lemma denominators (X : Fin 12 → Fin 2 → E) (k : ℕ) :
    ∃ n : ℕ, k < n ∧ ∀ j i, IsIntegral ℤ ((n:E) * X j i) := by
  classical
  let S := Finset.univ.image (fun r : Fin 12 × Fin 2 => X r.1 r.2)
  have : Algebra.IsAlgebraic ℤ E := ⟨fun z => IsFractionRing.isAlgebraic_iff ℤ ℚ E |>.mpr (.of_finite ℚ z)⟩
  obtain ⟨m,hm,hi⟩ := Algebra.IsAlgebraic.exists_integral_multiples ℤ S
  refine ⟨(k+1)*m.natAbs, Nat.lt_of_succ_le (Nat.le_mul_of_pos_right _
    (Int.natAbs_pos.mpr hm)),fun j i => ?_⟩
  have h := hi (X j i) (Finset.mem_image.mpr ⟨(j,i),Finset.mem_univ _,rfl⟩)
  have z : IsIntegral ℤ ((m.natAbs:E)*X j i) := by
    rw [zsmul_eq_mul] at h
    rw [← Int.cast_natCast,Int.natCast_natAbs,abs_eq_max_neg]
    rcases le_total m (-m) with e|e
    · rw [max_eq_right e,Int.cast_neg,neg_mul]; exact h.neg
    rw [max_eq_left e]; exact h
  rw [Nat.cast_mul,mul_assoc,← nsmul_eq_mul]
  exact z.nsmul _

def unitRow (σ : E →+* ℂ) (X : Fin 2 → E) (i : Fin 2) := factor X σ * σ (X i)

variable {K : Type*} [Field K] [NumberField K]
variable {p : ℕ} {x y : K} {t : Triple p x y}

theorem integral_rows (q : CoverPoint E t) (X : Fin 12 → Fin 2 → E)
    (nz : ∀ j, X j ≠ 0) (same : ∃ d : E, d ≠ 0 ∧ ∀ i, X 0 i = d * q.row i)
    (slots : ∀ g : Gal(E/ℚ), ∃ j, X j = g ∘ X 0)
    (complete : ∀ σ : E →+* ℂ, Completion (fun j => unitRow σ (X j))) :
    Nonempty (Approximation E t) := by
  classical
  obtain ⟨a,an,ae,al⟩ := equivariant (E:=E)
  let U (k : ℕ) (j : Fin 12) (i : Fin 2) := a (X j) k * X j i
  choose n hn hi using fun k => denominators (U k) k
  have hn0 (k : ℕ) : n k ≠ 0 := Nat.ne_of_gt (lt_of_le_of_lt (Nat.zero_le _) (hn k))
  let A (k : ℕ) (j : Fin 12) (i : Fin 2) : 𝓞 E := ⟨_,hi k j i⟩
  have row (k j i) : (A k j i:E) = (n k:E) * (a (X j) k * X j i) := rfl
  have h0 (k) : A k 0 ≠ 0 := by
    obtain ⟨i,hi⟩ := Function.ne_iff.mp (nz 0)
    intro e
    have h : (A k 0 i:E) = 0 := by rw [e]; rfl
    rw [row] at h
    exact (mul_ne_zero (Nat.cast_ne_zero.mpr (hn0 _)) (mul_ne_zero (an _ _) hi)) h
  have orb (k) (g : Gal(E/ℚ)) : ∃ j, ∀ i, (A k j i:E) = g (A k 0 i:E) := by
    obtain ⟨j,hj⟩ := slots g
    refine ⟨j,fun i => ?_⟩
    rw [row,row,hj,map_mul,map_mul,map_natCast,ae]
    rfl
  refine ⟨⟨q,fun k => ⟨A k,h0 k,orb k⟩,?_,fun k => (n k:ℂ)⁻¹,
    fun k => inv_ne_zero (Nat.cast_ne_zero.mpr (hn0 k)),?_,_,complete,?_⟩⟩
  · obtain ⟨d,hd,ed⟩ := same
    intro k
    refine ⟨(n k:E) * a (X 0) k * d,mul_ne_zero (mul_ne_zero
      (Nat.cast_ne_zero.mpr (hn0 k)) (an _ _)) hd, fun i => ?_⟩
    change (A k 0 i:E) = _
    rw [row,ed,mul_assoc,mul_assoc]
  · have h : Tendsto n atTop atTop :=
      tendsto_atTop_mono (fun k => (hn k).le) tendsto_id
    refine Tendsto.comp (tendsto_inv₀_cobounded (α:=ℂ)) (f:=fun k => (n k:ℂ)) ?_
    apply tendsto_norm_atTop_iff_cobounded.mp
    simp only [Complex.norm_natCast]
    exact tendsto_natCast_atTop_atTop.comp h
  intro σ j i
  change Tendsto (fun k => (n k:ℂ)⁻¹ * σ (A k j i:E)) _ _
  have cancel (k) := inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr (hn0 k) : (n k:ℂ) ≠ 0)
  simp_rw [row,map_mul,map_natCast,cancel]
  exact (al _ (nz j) σ).mul_const _

end QuadraticFermat.Arithmetic
