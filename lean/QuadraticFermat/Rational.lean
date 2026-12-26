import QuadraticFermat.Extension
import Mathlib.NumberTheory.NumberField.Cyclotomic.Basic

open NumberField Real OAI.NumberTheory.Beal.Spectral
namespace QuadraticFermat.Arithmetic

theorem large_coordinate {p a b c : ℕ} (hp : 17 ≤ p) (ha : a ≠ 0) (hb : b ≠ 0)
    (e : a^p + b^p = c^p) : 16 ≤ c := by
  have h (u v : ℕ) (hv : v ≠ 0) (eq : u^p + v^p = c^p) : u < c := by
    by_contra! le
    have := Nat.pow_le_pow_left le p
    have := Nat.pow_pos (n:=p) (Nat.pos_of_ne_zero hv)
    omega
  have ua := h a b hb e
  have ub := h b a ha (by rw [add_comm,e])
  by_contra! hs
  have f : (2:ℕ)*15^p < 16^p := by
    clear h e
    induction p, hp using Nat.le_induction with
    | base => norm_num
    | succ n _ ih =>
      rw [pow_succ,pow_succ,← mul_assoc]
      exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right ih (by decide : 0 < 15))
        (Nat.mul_le_mul_left _ (by decide))
  have u := Nat.pow_le_pow_left (show 16*a ≤ 15*c by omega) p
  have v := Nat.pow_le_pow_left (show 16*b ≤ 15*c by omega) p
  have w := Nat.mul_lt_mul_of_pos_right f (Nat.pow_pos (n:=p) (show 0 < c by omega))
  rw [mul_pow,mul_pow] at u v
  rw [← e,mul_add] at w
  rw [← e,mul_add] at u v
  linarith only [u,v,w]

variable {K : Type*} [Field K] [NumberField K]

lemma gcd_mem (I : FI K) (z : K) (a b : ℕ) (ha : (a:K)*z ∈ I) (hb : (b:K)*z ∈ I) :
    (a.gcd b:K)*z ∈ I := by
  let J : Submodule (𝓞 K) K := I
  have h := J.add_mem (J.toAddSubgroup.zsmul_mem ha (a.gcdA b))
    (J.toAddSubgroup.zsmul_mem hb (a.gcdB b))
  rw [zsmul_eq_mul,zsmul_eq_mul] at h
  rw [← Int.cast_natCast,Nat.gcd_eq_gcd_ab]
  push_cast
  change _ ∈ J
  convert h using 1
  ring

theorem denominator_height (σ : Emb K) {a b c : ℕ} (hc : c ≠ 0)
    (g : a.gcd (b.gcd c) = 1) :
    log c ≤ ht σ ((a:K)/c) ((b:K)/c) := by
  let x := (a:K)/c
  let y := (b:K)/c
  let I := ideal x y
  have nz : (c:K) ≠ 0 := by exact_mod_cast hc
  have hm : (c:K)⁻¹ ∈ I.val := by
    have h := gcd_mem I.val (c:K)⁻¹ a (b.gcd c)
      (by rw [← div_eq_mul_inv]; exact mem_x x y)
      (gcd_mem I.val (c:K)⁻¹ b c (by rw [← div_eq_mul_inv]; exact mem_y x y)
        (by rw [mul_inv_cancel₀ nz]; exact mem_one x y))
    rwa [g,Nat.cast_one,one_mul] at h
  obtain ⟨n,hn,h,_⟩ := coordinate_index I σ _ (inv_ne_zero nz) hm
  simp only [map_inv₀,map_natCast,norm_inv,Complex.norm_natCast] at h
  have r : (1:ℝ) ≤ radius x y (σ 0)*radius x y (σ 1) :=
    one_le_mul_of_one_le_of_one_le (rad_one ..) (rad_one ..)
  have e : (c:ℝ)^2 ≤ exp (2*ht σ x y) := by
    apply le_of_mul_le_mul_right _ (norm_pos I)
    rw [show I = ideal x y from rfl,← ht_eq]
    refine le_trans ?_ r
    have le : normI I ≤ (c:ℝ)⁻¹ * (c:ℝ)⁻¹ := by
      rw [h]; exact le_mul_of_one_le_left (norm_pos _).le (by exact_mod_cast hn)
    refine (mul_le_mul_of_nonneg_left le (sq_nonneg _)).trans ?_
    have : (c:ℝ) ≠ 0 := by exact_mod_cast hc
    field_simp
    exact le_rfl
  have hlog := log_le_log (by positivity) e
  rw [log_pow,log_exp] at hlog
  push_cast at hlog
  exact le_of_mul_le_mul_left hlog (by norm_num)

theorem small_field :
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : Algebra.IsQuadraticExtension ℚ L),
      D L = log 3 := by
  let L := CyclotomicField 3 ℚ
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have : IsCyclotomicExtension {3} ℚ L := by
    convert CyclotomicField.isCyclotomicExtension 3 ℚ using 1
    exact Subsingleton.elim _ _
  have h : Algebra.IsQuadraticExtension ℚ L := ⟨by
    rw [IsCyclotomicExtension.Rat.finrank 3 L]
    decide⟩
  exact ⟨L,inferInstance,inferInstance,h,by
    unfold D
    rw [IsCyclotomicExtension.Rat.discr_prime 3 L]
    norm_num⟩


/-- In particular, this estimate works before proving that the line joining
a solution to its conjugate is nondegenerate. -/
theorem global_data [Algebra.IsQuadraticExtension ℚ K]
    (sp : SpectralInequality) {p : ℕ} (ho : Odd p) (h17 : 17 ≤ p)
    {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) (eq : x^p+y^p=1) :
    Nonempty (GlobalData K p (ht (embeddings K) x y) (D K)) := by
  obtain ⟨t,chosen⟩ := Triple.two_coordinates (embeddings K) ho hx hy eq
  obtain ⟨E,field,nf,gal,tc,⟨q⟩⟩ := common_field t
  obtain ⟨rows⟩ := q.approximation
  obtain ⟨r⟩ := rows.realize h17 ho
  exact r.data (embeddings K) (by omega) chosen sp

/-- A primitive positive integral solution has height at least log 16.
Applying the spectral comparison over the third cyclotomic field contradicts
this. No classification of rational points is used. -/
theorem rational_fermat (sp : SpectralInequality) {p : ℕ} (ho : Odd p) (h17 : 17 ≤ p) :
    FermatLastTheoremWith ℚ p := by
  apply fermatLastTheoremFor_iff_rat.mp
  apply fermatLastTheoremWith_of_fermatLastTheoremWith_coprime
  intro a b c ha hb hc hg e
  have cop : a.gcd (b.gcd c) = 1 := by
    simp only [Finset.gcd_insert,Finset.gcd_singleton,id_eq,normalize_eq] at hg
    exact hg
  obtain ⟨L,field,nf,quad,hd⟩ := small_field
  have cz : (c:L) ≠ 0 := by exact_mod_cast hc
  let x := (a:L)/c
  let y := (b:L)/c
  have hx : x ≠ 0 := div_ne_zero (by exact_mod_cast ha) cz
  have hy : y ≠ 0 := div_ne_zero (by exact_mod_cast hb) cz
  have eq : x^p+y^p=1 := by
    unfold x y
    rw [div_pow,div_pow,← add_div,div_eq_iff (pow_ne_zero _ cz),one_mul]
    exact_mod_cast e
  obtain ⟨g⟩ := global_data sp ho h17 hx hy eq
  let H := ht (embeddings L) x y
  have h : 4*log 2 ≤ H := by
    have lo : (2:ℝ)^4 ≤ c := by exact_mod_cast large_coordinate h17 ha hb e
    have l := log_le_log (by norm_num) lo
    rw [log_pow] at l
    push_cast at l
    exact l.trans (denominator_height _ hc cop)
  have hz : 0 ≤ H := by linarith [log_two_gt_d9]
  have d := comparison_height h17 hz (by rw [hd]; linarith [log_three_gt_d9]) g.comparison
  unfold heightBound at d
  rw [hd] at d
  have u := mul_le_mul_of_nonneg_right (show (17:ℝ) ≤ p by exact_mod_cast h17) hz
  linarith only [d,u,h,log_two_gt_d9,log_three_lt_d9]

end QuadraticFermat.Arithmetic
