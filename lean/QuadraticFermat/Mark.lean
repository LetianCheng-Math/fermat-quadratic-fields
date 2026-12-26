import QuadraticFermat.Frame
noncomputable section
open NumberField Real
open scoped ComplexConjugate
namespace QuadraticFermat.Arithmetic
variable {K : Type*} [Field K] [NumberField K] {p : ℕ}

/-- At a real place, opposite signs give the full power saving. -/
private lemma real_gap {a b : ℂ} (ho : Odd p) (ha : a ≠ 0)
    (hb : ‖b‖ ≤ ‖a‖) (hr : conj (-b/a) = -b/a)
    (small : ‖a^p+b^p‖ < ‖a‖^p) :
    ‖a‖^p * ‖a+b‖ ≤ ‖a‖ * ‖a^p+b^p‖ := by
  obtain ⟨t,ht⟩ := Complex.conj_eq_iff_real.mp hr
  have e : b = -(t:ℂ)*a := by
    have := (div_eq_iff ha).mp ht
    linear_combination -this
  have g : a^p+b^p = ((↑(1-t^p : ℝ)):ℂ) * a^p := by
    rw [e,mul_pow,ho.neg_pow]; push_cast; ring
  have q : a+b = ((↑(1-t : ℝ)):ℂ) * a := by rw [e]; push_cast; ring
  have pos := norm_pos_iff.mpr ha
  rw [e,norm_mul,norm_neg,Complex.norm_real,Real.norm_eq_abs] at hb
  have tl := le_of_mul_le_mul_right (show |t| *‖a‖ ≤ 1*‖a‖ by simpa using hb) pos
  have tp := (le_abs_self t).trans tl
  rw [g,norm_mul,Complex.norm_real,norm_pow,Real.norm_eq_abs] at small
  have st : |1-t^p| < 1 := lt_of_mul_lt_mul_right
    (by simpa using small : |1-t^p| *‖a‖^p < 1*‖a‖^p) (by positivity)
  have tn : 0 < t := ho.pow_pos_iff.mp (by linarith [le_abs_self (1-t^p)])
  have step : |1-t| ≤ |1-t^p| := by
    rw [abs_of_nonneg (sub_nonneg.mpr tp)]
    exact (sub_le_sub_left (pow_le_of_le_one tn.le tp (by obtain ⟨k,e⟩ := ho; omega)) 1).trans (le_abs_self _)
  rw [q,g,norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,
    Real.norm_eq_abs,Real.norm_eq_abs,norm_pow]
  calc
    _ ≤ ‖a‖^p * (|1-t^p| * ‖a‖) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right step pos.le) (by positivity)
    _ = _ := by ring

variable {x y : K}
structure Triple (p : ℕ) (x y : K) where
  a : K
  b : K
  c : K
  na : a ≠ 0
  nb : b ≠ 0
  nc : c ≠ 0
  ma : a ∈ (ideal x y).val
  mb : b ∈ (ideal x y).val
  mc : c ∈ (ideal x y).val
  eq : a^p+b^p+c^p = 0
  rad : ∀ τ : K →ₐ[ℚ] ℂ, radius x y τ = max (max ‖τ a‖ ‖τ b‖) ‖τ c‖
  perm : [a,b,c].Perm [x,y,-1]

namespace Triple

def base (ho : Odd p) (hx : x ≠ 0) (hy : y ≠ 0) (e : x^p+y^p=1) : Triple p x y where
  a := x
  b := y
  c := -1
  na := hx
  nb := hy
  nc := neg_ne_zero.mpr one_ne_zero
  ma := mem_x x y
  mb := mem_y x y
  mc := by
    change - (1:K) ∈ ((ideal x y).val : Submodule (𝓞 K) K)
    exact Submodule.neg_mem _ (mem_one x y)
  eq := by rw [e,ho.neg_pow,one_pow,add_neg_cancel]
  rad := by intro τ; simp [radius]
  perm := .refl _

variable (t : Triple p x y)

def rotate : Triple p x y where
  a := t.b
  b := t.c
  c := t.a
  na := t.nb
  nb := t.nc
  nc := t.na
  ma := t.mb
  mb := t.mc
  mc := t.ma
  eq := by linear_combination t.eq
  rad := by intro τ; rw [t.rad]; ac_rfl
  perm := (List.perm_append_comm (l₁:=[t.b,t.c]) (l₂:=[t.a])).trans t.perm

def swap : Triple p x y where
  a := t.b
  b := t.a
  c := t.c
  na := t.nb
  nb := t.na
  nc := t.nc
  ma := t.mb
  mb := t.ma
  mc := t.mc
  eq := by linear_combination t.eq
  rad := by intro τ; rw [t.rad,max_comm ‖τ t.a‖]
  perm := (List.Perm.swap _ _ _).trans t.perm

def good (τ : K →ₐ[ℚ] ℂ) (p : ℕ) (x y u : K) := (radius x y τ)^p ≤ 2*‖τ u‖^p

lemma sum_eq (τ : K →ₐ[ℚ] ℂ) : (τ t.a)^p+(τ t.b)^p = -(τ t.c)^p := by
  have h := congrArg τ t.eq
  simp only [map_add,map_pow,map_zero] at h
  exact eq_neg_of_add_eq_zero_left h

lemma either_good (τ : K →ₐ[ℚ] ℂ) : good τ p x y t.a ∨ good τ p x y t.b := by
  have e := congrArg norm (t.sum_eq τ)
  rw [norm_neg,norm_pow] at e
  have b := norm_add_le ((τ t.a)^p) ((τ t.b)^p)
  rw [e,norm_pow,norm_pow] at b
  unfold good
  rw [t.rad]
  rcases le_total (max ‖τ t.a‖ ‖τ t.b‖) ‖τ t.c‖ with h|h
  · rw [max_eq_right h]
    by_cases l : ‖τ t.a‖^p ≤ ‖τ t.b‖^p
    · exact .inr (by linarith)
    · exact .inl (by linarith)
  rw [max_eq_left h]
  rcases le_total ‖τ t.a‖ ‖τ t.b‖ with l|l
  · rw [max_eq_right l]; right; linarith [pow_nonneg (norm_nonneg (τ t.b)) p]
  · rw [max_eq_left l]; left; linarith [pow_nonneg (norm_nonneg (τ t.a)) p]

lemma if_marked (τ : K →ₐ[ℚ] ℂ) (ho : Odd p)
    (real : ∀ u : K, conj (τ u) = τ u) (h : ¬good τ p x y t.c) :
    (radius x y τ)^p * ‖τ (t.a+t.b)‖ ≤ radius x y τ * ‖τ t.c‖^p := by
  have he := t.sum_eq τ
  have lt : ‖τ t.c‖^p < (radius x y τ)^p := by
    unfold good at h; linarith [pow_nonneg (norm_nonneg (τ t.c)) p]
  have hmax : radius x y τ = max ‖τ t.a‖ ‖τ t.b‖ := by
    rw [t.rad] at lt ⊢
    exact max_eq_left (le_of_not_gt (by
      intro gt
      rw [max_eq_right gt.le] at lt; exact lt_irrefl _ lt))
  have e : ‖τ t.a ^p + τ t.b ^p‖ = ‖τ t.c‖^p := by rw [he,norm_neg,norm_pow]
  rw [map_add]
  rcases le_total ‖τ t.a‖ ‖τ t.b‖ with a|a
  · rw [hmax,max_eq_right a] at lt ⊢
    rw [add_comm (τ t.a),← e,add_comm ((τ t.a)^p)]
    apply real_gap ho ((map_ne_zero _).mpr t.nb) a
    · rw [map_div₀,map_neg,real,real]
    rw [add_comm,e]; exact lt
  · rw [hmax,max_eq_left a] at lt ⊢
    rw [← e]
    apply real_gap ho ((map_ne_zero _).mpr t.na) a
    · rw [map_div₀,map_neg,real,real]
    rw [e]; exact lt

variable (σ : Emb K)
lemma weaker (ho : Odd p) (g : good (σ 0) p x y t.c) :
    radius x y (σ 1)^p ≤ 2*exp (2*ht σ x y)*‖σ 1 t.c‖^p := by
  have lo (u : K) (hu : u ≠ 0) (mem : u ∈ (ideal x y).val) :
      normI (ideal x y) ≤ ‖σ 0 u‖*‖σ 1 u‖ := by
    obtain ⟨q,hq,e,_⟩ := coordinate_index _ σ u hu mem
    rw [e]
    exact le_mul_of_one_le_left (norm_pos _).le (by exact_mod_cast hq)
  have h0 := (zero_lt_one.trans_le (rad_one x y (σ 0)))
  have h1 := (zero_lt_one.trans_le (rad_one x y (σ 1)))
  have he := ht_eq σ x y
  by_cases h : good (σ 1) p x y t.c
  · have ub (τ : K →ₐ[ℚ] ℂ) : ‖τ t.c‖ ≤ radius x y τ := by rw [t.rad]; exact le_max_right ..
    have l := (lo t.c t.nc t.mc).trans
      (mul_le_mul (ub _) (ub _) (norm_nonneg _) h0.le)
    rw [he] at l
    have le := le_of_mul_le_mul_right (show 1*normI (ideal x y) ≤ _ by simpa using l)
      (norm_pos _)
    exact h.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
  have real (u : K) : conj (σ 1 u) = σ 1 u := by
    let τ := RingHom.equivRatAlgHom K ℂ ((starRingEnd ℂ).comp (σ 1).toRingHom)
    have eq (v : K) : conj (σ 1 v) = τ v := rfl
    obtain ⟨i,hi⟩ := σ.surjective τ
    fin_cases i
    · have e (v : K) : ‖σ 0 v‖ = ‖σ 1 v‖ := by
        rw [show σ 0 = τ from hi,← eq,Complex.norm_conj]
      apply (h _).elim
      unfold good radius at g ⊢
      simpa only [e] using g
    · rw [eq,← hi]; rfl
  have ns : t.a+t.b ≠ 0 := by
    intro e
    have f : t.a = -t.b := eq_neg_of_add_eq_zero_left e
    have a := t.eq
    rw [f,ho.neg_pow,neg_add_cancel,zero_add] at a
    exact pow_ne_zero p t.nc a
  have mem : t.a+t.b ∈ (ideal x y).val :=
    ((ideal x y).val : Submodule (𝓞 K) K).add_mem t.ma t.mb
  have l := lo _ ns mem
  have b : ‖σ 0 (t.a+t.b)‖ ≤ 2*radius x y (σ 0) := by
    rw [map_add,t.rad,two_mul]
    exact (norm_add_le ..).trans (add_le_add (le_max_of_le_left (le_max_left ..))
      (le_max_of_le_left (le_max_right ..)))
  have step := t.if_marked (σ 1) ho real h
  apply le_of_mul_le_mul_right _ (norm_pos (ideal x y))
  calc
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (l.trans (mul_le_mul_of_nonneg_right b (norm_nonneg _))) (by positivity)
    _ = 2*radius x y (σ 0)*(radius x y (σ 1)^p*‖σ 1 (t.a+t.b)‖) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left step (by positivity)
    _ = _ := by linear_combination 2*‖σ 1 t.c‖^p*he


def coord (σ : Emb K) (x y u : K) :=
  (log ‖σ 0 u‖+log ‖σ 1 u‖-log (normI (ideal x y)))/2

lemma log_bound {u : K} (nz : u ≠ 0) (g : good (σ 0) p x y u)
    {e : ℝ} (h : radius x y (σ 1)^p ≤ 2 * exp (2*e) * ‖σ 1 u‖^p) :
    p*ht σ x y-e-log 2 ≤ p*coord σ x y u := by
  have h0 := zero_lt_one.trans_le (rad_one x y (σ 0))
  have h1 := zero_lt_one.trans_le (rad_one x y (σ 1))
  have u0 := norm_pos_iff.mpr ((map_ne_zero (σ 0)).mpr nz)
  have u1 := norm_pos_iff.mpr ((map_ne_zero (σ 1)).mpr nz)
  have hI := norm_pos (ideal x y)
  have a := Real.log_le_log (pow_pos h0 p) g
  have b := Real.log_le_log (pow_pos h1 p) h
  rw [log_mul (by norm_num) (by positivity), log_pow,log_pow] at a
  rw [log_mul (by positivity) (by positivity),log_mul (by norm_num) (by positivity),
    log_exp,log_pow,log_pow] at b
  rw [ht,log_div (by positivity) hI.ne',log_mul h0.ne' h1.ne',coord]
  linarith

def Preferred (t : Triple p x y) (σ : Emb K) :=
  p*ht σ x y-log 2 ≤ p*coord σ x y t.a ∧
  p*ht σ x y-ht σ x y-log 2 ≤ p*coord σ x y t.b

lemma prefer (ho : Odd p) (a : good (σ 0) p x y t.a) (b : good (σ 0) p x y t.b)
    (c : good (σ 1) p x y t.a) : t.Preferred σ := by
  constructor
  · simpa using log_bound σ t.na a (e:=0) (by simpa [good] using c)
  · exact log_bound σ t.nb b (t.rotate.rotate.weaker σ ho b)

lemma either_preferred (ho : Odd p) (a : good (σ 0) p x y t.a) (b : good (σ 0) p x y t.b) :
    ∃ u : Triple p x y, u.Preferred σ := by
  rcases t.either_good (σ 1) with l|l
  · exact ⟨t,t.prefer σ ho a b l⟩
  · exact ⟨t.swap,t.swap.prefer σ ho b a l⟩

/-- Choose one ordering for both embeddings, including different smallest
coordinates at the two real embeddings. -/
theorem two_coordinates (ho : Odd p) (hx : x ≠ 0) (hy : y ≠ 0) (e : x^p+y^p=1) :
    ∃ u : Triple p x y, u.Preferred σ := by
  let T := base ho hx hy e
  rcases T.either_good (σ 0) with a|b
  · rcases T.rotate.either_good (σ 0) with b|c
    · exact T.either_preferred σ ho a b
    · exact T.rotate.rotate.either_preferred σ ho c a
  · rcases T.rotate.rotate.either_good (σ 0) with c|a
    · exact T.rotate.either_preferred σ ho b c
    · exact T.either_preferred σ ho a b

end Triple
end QuadraticFermat.Arithmetic
