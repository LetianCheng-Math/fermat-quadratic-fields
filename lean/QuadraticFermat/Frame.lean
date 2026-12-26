import QuadraticFermat.IdealHeight
import QuadraticFermat.Primitive
import QuadraticFermat.Units

noncomputable section
open NumberField Real FractionalIdeal
open scoped nonZeroDivisors
namespace QuadraticFermat.Arithmetic
variable {K : Type*} [Field K] [NumberField K]

/-- Coordinates are kept in their original chart (x,y,−1). -/
def ideal (x y : K) : (FI K)ˣ :=
  Units.mk0 ((spanSingleton (𝓞 K)⁰ x ⊔ spanSingleton (𝓞 K)⁰ y) ⊔ (1 : FI K)) (by
    intro e
    have h : (1 : FI K) ≤ 0 := le_sup_right.trans_eq e
    have q : (1:K) ∈ (0:FI K) := h (by simp)
    simp at q)

lemma mem_x (x y : K) : x ∈ (ideal x y).val :=
  spanSingleton_le_iff_mem.mp (le_sup_left.trans le_sup_left)
lemma mem_y (x y : K) : y ∈ (ideal x y).val :=
  spanSingleton_le_iff_mem.mp (le_sup_right.trans le_sup_left)
lemma mem_one (x y : K) : (1:K) ∈ (ideal x y).val :=
  spanSingleton_le_iff_mem.mp (by rw [spanSingleton_one]; exact le_sup_right)

def radius (x y : K) (σ : K →ₐ[ℚ] ℂ) : ℝ := max (max ‖σ x‖ ‖σ y‖) 1
lemma rad_one (x y : K) (σ : K →ₐ[ℚ] ℂ) : 1 ≤ radius x y σ := le_max_right _ _
lemma rad_x (x y : K) (σ : K →ₐ[ℚ] ℂ) : ‖σ x‖ ≤ radius x y σ :=
  le_max_of_le_left (le_max_left _ _)
lemma rad_y (x y : K) (σ : K →ₐ[ℚ] ℂ) : ‖σ y‖ ≤ radius x y σ :=
  le_max_of_le_left (le_max_right _ _)

def ht (σ : Emb K) (x y : K) : ℝ :=
  log (radius x y (σ 0)*radius x y (σ 1) / normI (ideal x y))/2

lemma ht_eq (σ : Emb K) (x y : K) :
    radius x y (σ 0)*radius x y (σ 1) = exp (2*ht σ x y)*normI (ideal x y) := by
  have h0 : 0 < radius x y (σ 0) := zero_lt_one.trans_le (rad_one ..)
  have h1 : 0 < radius x y (σ 1) := zero_lt_one.trans_le (rad_one ..)
  have hn := norm_pos (ideal x y)
  rw [ht,mul_div_cancel₀ _ (two_ne_zero' ℝ),exp_log (by positivity),div_mul_cancel₀ _ hn.ne']

lemma index_bound (σ : Emb K) {x y z : K} (hz : z ≠ 0) (mem : z ∈ (ideal x y).val)
    (bound : ∀ s : K →ₐ[ℚ] ℂ, ‖s z‖ ≤ radius x y s) :
    ∃ q : ℕ, 1 ≤ q ∧ (q:ℝ) ≤ exp (2*ht σ x y) ∧
      (q=1 → spanSingleton (𝓞 K)⁰ z = (ideal x y).val) := by
  obtain ⟨q,hq,e,eq⟩ := coordinate_index _ σ z hz mem
  refine ⟨q,hq,?_,eq⟩
  apply le_of_mul_le_mul_right _ (norm_pos (ideal x y))
  rw [← e,← ht_eq]
  exact mul_le_mul (bound _) (bound _) (norm_nonneg _)
    (zero_le_one.trans (rad_one ..))

lemma unit_of_span {x : K} (h : spanSingleton (𝓞 K)⁰ x = 1) : IntegralUnit x := by
  constructor
  · have hx := spanSingleton_le_iff_mem.mp h.le
    obtain ⟨a,ha⟩ := (mem_one_iff (𝓞 K)⁰).mp hx
    rw [← ha]
    exact a.property
  · have e := congrArg (FractionalIdeal.absNorm (R:=𝓞 K)) h
    rw [FractionalIdeal.absNorm_span_singleton,map_one] at e
    exact eq_or_eq_neg_of_abs_eq (e.trans (abs_one.symm))

lemma height_index (σ : Emb K) {x y : K} (hx : x ≠ 0) (hy : y ≠ 0)
    (hu : ¬ (IntegralUnit x ∧ IntegralUnit y)) :
    ∃ q : ℕ, 2 ≤ q ∧ (q:ℝ) ≤ exp (2*ht σ x y) := by
  obtain ⟨a,ap,ab,ae⟩ := index_bound σ hx (mem_x x y) (rad_x x y)
  obtain ⟨b,bp,bb,be⟩ := index_bound σ hy (mem_y x y) (rad_y x y)
  obtain ⟨c,cp,cb,ce⟩ := index_bound σ one_ne_zero (mem_one x y)
    (fun s => by simp only [map_one,norm_one]; exact rad_one ..)
  by_cases h : 2 ≤ a
  · exact ⟨a,h,ab⟩
  by_cases l : 2 ≤ b
  · exact ⟨b,l,bb⟩
  by_cases r : 2 ≤ c
  · exact ⟨c,r,cb⟩
  have e := ce (by omega)
  rw [spanSingleton_one] at e
  exact (hu ⟨unit_of_span ((ae (by omega)).trans e.symm),
    unit_of_span ((be (by omega)).trans e.symm)⟩).elim

lemma det_nonzero {u v : K} (x y : ℤ × ℤ) (hy : eval₂ u v y ≠ 0)
    (irr : ∀ q : ℚ, eval₂ u v x ≠ algebraMap ℚ K q * eval₂ u v y) :
    det₂ x y ≠ 0 := by
  intro e
  unfold eval₂ at *
  unfold det₂ at e
  have h : (x.1:K)*y.2 - (x.2:K)*y.1 = 0 := by exact_mod_cast e
  by_cases a : y.1 = 0
  · have b : (y.2:K) ≠ 0 := by intro z; simp [a,z] at hy
    apply irr ((x.2:ℚ)/y.2)
    rw [map_div₀,map_intCast,map_intCast]
    field_simp
    linear_combination u*h
  · have b : (y.1:K) ≠ 0 := by exact_mod_cast a
    apply irr ((x.1:ℚ)/y.1)
    rw [map_div₀,map_intCast,map_intCast]
    field_simp
    linear_combination -v*h

variable [Algebra.IsQuadraticExtension ℚ K]

theorem pairwise_irrational {p : ℕ} (hp : p.Prime) (h5 : 5 ≤ p)
    (flt : FermatLastTheoremWith ℚ p) {x y : K} (hx : x ≠ 0) (hy : y ≠ 0)
    (eq : x^p+y^p=1) (q : ℚ) : x ≠ algebraMap ℚ K q * y := by
  intro e
  have ho := hp.odd_of_ne_two (by omega)
  have eq' : (-(x/y))^p + (y⁻¹)^p = 1 := by
    rw [ho.neg_pow,div_pow,inv_pow]
    field_simp
    linear_combination -eq
  apply no_rational_coordinate hp h5 flt (neg_ne_zero.mpr (div_ne_zero hx hy))
    (inv_ne_zero hy) eq' (-q)
  rw [e,mul_div_cancel_right₀ _ hy,map_neg]


omit [Algebra.IsQuadraticExtension ℚ K] in
private lemma eval_map (σ : K →ₐ[ℚ] ℂ) (u v : K) (a : ℤ × ℤ) :
    eval₂ (σ u) (σ v) a = σ (eval₂ u v a) := by simp [eval₂]

/-- The lattice, discriminant, height and line all come from the same solution. -/
theorem conjugate_line (σ : Emb K) {p : ℕ} (hp : p.Prime) (h5 : 5 ≤ p)
    (flt : FermatLastTheoremWith ℚ p) {x y : K} (hx : x ≠ 0) (hy : y ≠ 0)
    (eq : x^p+y^p=1) :
    ∃ a b : ℤ, ∃ c : ℕ, Ordered a b c ∧ PermutedLine a b c x y (-1) ∧
      Nonempty (LatticeData c (ht σ x y) (D K)) := by
  let I := ideal x y
  let u := basis I 0
  let v := basis I 1
  obtain ⟨X,hX⟩ := coordinates I x (mem_x x y)
  obtain ⟨Y,hY⟩ := coordinates I y (mem_y x y)
  obtain ⟨Z,hZ⟩ := coordinates I (-1) (by
    change - (1:K) ∈ (I.val : Submodule (𝓞 K) K)
    exact Submodule.neg_mem _ (mem_one x y))
  have eX : eval₂ u v X = x := hX
  have eY : eval₂ u v Y = y := hY
  have eZ : eval₂ u v Z = -1 := hZ
  have ab : det₂ X Y ≠ 0 := det_nonzero (u:=u) (v:=v) X Y (by rwa [eY])
    (fun q => by rw [eX,eY]; exact pairwise_irrational hp h5 flt hx hy eq q)
  have bc : det₂ Y Z ≠ 0 := det_nonzero (u:=u) (v:=v) Y Z (by simp [eZ])
    (fun q => by
      rw [eY,eZ,mul_neg_one,← map_neg]
      exact no_rational_coordinate hp h5 flt hy hx ((add_comm ..).trans eq) (-q))
  have ca : det₂ Z X ≠ 0 := by
    have f := det_nonzero (u:=u) (v:=v) X Z (by simp [eZ])
      (fun q => by
        rw [eX,eZ,mul_neg_one,← map_neg]
        exact no_rational_coordinate hp h5 flt hx hy eq (-q))
    rw [show det₂ Z X = -det₂ X Z by unfold det₂; ring]
    exact neg_ne_zero.mpr f
  have on : OnLine (det₂ Y Z) (det₂ Z X) (det₂ X Y) x y (-1) := by
    have t := cross_relation u v X Y Z
    rwa [eX,eY,eZ] at t
  let M := max (max (det₂ Y Z).natAbs (det₂ Z X).natAbs) (det₂ X Y).natAbs
  obtain ⟨a,b,c,hc,hl,bound⟩ := primitive_line (L:=M) bc ca ab
    (le_max_of_le_left (le_max_left ..)) (le_max_of_le_left (le_max_right ..))
    (le_max_right ..) on
  refine ⟨a,b,c,hc,hl,?_⟩
  have aux (r s : ℤ × ℤ) (cr : c ≤ (det₂ r s).natAbs)
      (fr : ∀ τ : K →ₐ[ℚ] ℂ, ‖τ (eval₂ u v r)‖ ≤ radius x y τ)
      (fs : ∀ τ : K →ₐ[ℚ] ℂ, ‖τ (eval₂ u v s)‖ ≤ radius x y τ) :
      Nonempty (LatticeData c (ht σ x y) (D K)) :=
    ⟨⟨r,s,σ 0 u,σ 0 v,σ 1 u,σ 1 v,radius x y (σ 0),radius x y (σ 1),
      normI I,norm_pos I,cr,covolume I σ,ht_eq σ x y,
      by rw [eval_map]; exact fr _, by rw [eval_map]; exact fs _,
      by rw [eval_map]; exact fr _, by rw [eval_map]; exact fs _⟩⟩
  have fX (τ : K →ₐ[ℚ] ℂ) : ‖τ (eval₂ u v X)‖ ≤ radius x y τ := by rw [eX]; exact rad_x ..
  have fY (τ : K →ₐ[ℚ] ℂ) : ‖τ (eval₂ u v Y)‖ ≤ radius x y τ := by rw [eY]; exact rad_y ..
  have fZ (τ : K →ₐ[ℚ] ℂ) : ‖τ (eval₂ u v Z)‖ ≤ radius x y τ := by
    rw [eZ,map_neg,map_one,norm_neg,norm_one]; exact rad_one ..
  rcases le_max_iff.mp bound with h|h
  · rcases le_max_iff.mp h with h|h
    · exact aux Y Z h fY fZ
    · exact aux Z X h fZ fX
  · exact aux X Y h fX fY
end QuadraticFermat.Arithmetic
