import QuadraticFermat.SpectralFlags

noncomputable section
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Real
namespace QuadraticFermat.Local
variable {K : Type*} [Field K] {p n : ℕ} [Fact p.Prime]

/-- The embedding on the base need only induce the given absolute value.
This permits restricting a fixed embedding of an auxiliary number field. -/
def Realizes (K : Type*) [Field K] [NumberField K] (p : ℕ) [Fact p.Prime]
    (σ : K →+* PadicAlgCl p) (ram : Bool) : Prop :=
  ∃ v : FinPlace K, v.resPrime.val = p ∧ (∀ z, ‖σ z‖ = v.abv z) ∧ (ram = false ↔ v.e = 1)

theorem discrete_of_place [NumberField K] {σ : K →+* PadicAlgCl p}
    (h : Realizes K p σ false) : Discrete σ := by
  obtain ⟨v,hp,hn,he⟩ := h
  have e := he.mp rfl
  intro z a ha hv
  have nz : z ≠ 0 := by intro eq; exact hv.ne (by rw [eq,map_zero])
  have hs : v.step = (p:ℝ) := by simpa only [e,pow_one,hp] using v.step_pow_e
  let b : ℤ := (v.valuation K z).log
  have h' : VExact p (σ z) (-(b:ℝ)) := by
    rw [VExact,neg_neg,Real.rpow_intCast,hn,v.abv_eq_step nz,hs]
  have hba := hv.unique h'
  have hb : 0 ≤ -b := by exact_mod_cast (hba ▸ ha : 0 ≤ -(b:ℝ))
  exact ⟨(-b).toNat,by rw [← Int.cast_natCast,Int.toNat_of_nonneg hb,Int.cast_neg,hba]⟩

/-- The raw radicals at a place, before valuation normalization. -/
structure Fibre (K : Type*) [Field K] (n : ℕ) where
  p : ℕ
  [prime : Fact p.Prime]
  σ : K →+* PadicAlgCl p
  ram : Bool
  realizes : ∃ nf : NumberField K, @Realizes K _ nf p prime σ ram
  μ : ℝ
  mass : 0 ≤ μ
  x : K
  y : K
  hn : 17 ≤ n
  hx : x ≠ 0
  hy : y ≠ 0
  eq : x^n+y^n=1
  w : PadicAlgCl p
  r : PadicAlgCl p
  U : PadicAlgCl p
  omega : w^2+w+1=0
  square : r^2=σ (-(x/y)^n)
  cube : U^3=(1+r)/(1-r)

attribute [instance] Fibre.prime

namespace Fibre
variable (t : Fibre K n)

theorem discrete (h : t.ram = false) : Discrete t.σ := by
  obtain ⟨nf,hr⟩ := t.realizes
  rw [h] at hr
  exact discrete_of_place hr

def z : K := -(t.x/t.y)^n
def a := -log ‖t.σ t.z‖ / log t.p

theorem value : VExact t.p (t.σ t.z) t.a := by
  apply VExact.of_log
  exact (map_ne_zero t.σ).mpr (neg_ne_zero.mpr (pow_ne_zero n (div_ne_zero t.hx t.hy)))

theorem complement : 1-t.z = (t.y⁻¹)^n := by
  have h := t.eq
  have hn := pow_ne_zero n t.hy
  rw [z,sub_neg_eq_add,div_pow,inv_pow]
  field_simp
  linear_combination h

variable [Algebra ℚ K] [Algebra.IsQuadraticExtension ℚ K]
theorem threshold_pow {b : ℝ} {x : K} (h : VExact t.p (t.σ (x^n)) b) (hb : 0 < b) :
    threshold (kind t.p t.ram) ≤ b := by
  rw [map_pow] at h
  have hn : 17 ≤ (n:ℝ) := by exact_mod_cast t.hn
  have hn' : 0 < (n:ℝ) := by linarith
  have he := h.of_pow (by have := t.hn; omega)
  have hpos := div_pos hb hn'
  cases hr : t.ram
  · obtain ⟨k,hk⟩ := t.discrete hr x _ hpos.le he
    have kg : 0 < k := by exact_mod_cast hk ▸ hpos
    have kl : (1:ℝ) ≤ k := by exact_mod_cast kg
    have low := (le_div_iff₀ hn').mp (kl.trans_eq hk.symm)
    have ht : threshold (kind t.p false) = 17 := by unfold kind; split_ifs <;> first | rfl | contradiction
    rw [ht]; linarith
  · have low := (le_div_iff₀ hn').mp (half_step _ x he hpos)
    have ht : threshold (kind t.p true) = 17/2 := by unfold kind; split_ifs <;> first | rfl | contradiction
    rw [ht]; linarith

def flip := decide (t.a < 0)
def root := if t.flip then t.r⁻¹ else t.r
def param := if t.flip then -t.U else t.U
def ratio := if t.flip then t.z⁻¹ else t.z

theorem shape : Shape t.σ t.ram t.root t.ratio t.flip |t.a| := by
  have h := t.value
  rcases lt_trichotomy t.a 0 with lt|eq|gt
  · simp only [root,ratio,flip,decide_eq_true lt,ite_true,abs_of_neg lt]
    have hv : VExact t.p (t.σ t.z⁻¹) (-t.a) := by rw [map_inv₀]; exact h.inv
    have hpow : VExact t.p (t.σ ((t.x/t.y)⁻¹^n)) (-t.a) := by
      simpa only [z,inv_neg,map_neg,neg_neg,inv_pow] using hv.neg
    exact .active _ _ (t.threshold_pow hpow (neg_pos.mpr lt)) hv
  · simp only [root,ratio,flip,eq,lt_self_iff_false,decide_false,abs_zero]
    rw [eq] at h
    have aux : VExact t.p (1-t.r^2) (-log ‖t.σ (t.y⁻¹^n)‖ / log t.p) := by
      rw [t.square,← show t.z = -(t.x/t.y)^n from rfl,← map_one t.σ,← map_sub,t.complement]
      exact VExact.of_log ((map_ne_zero _).mpr (pow_ne_zero _ (inv_ne_zero t.hy)))
    have pow := aux
    rw [t.square,← show t.z = -(t.x/t.y)^n from rfl,← map_one t.σ,← map_sub,t.complement] at pow
    have bound := VExact.one.bound.sub h.bound
    rw [show t.σ t.z = t.r^2 from t.square.symm] at bound
    rcases (aux.bound_iff.mp bound).eq_or_lt with e|pos
    · rw [← e] at aux
      exact .units h aux
    · exact .positive _ (t.threshold_pow pow pos) h aux
  · simp only [root,ratio,flip,decide_eq_false gt.not_gt,abs_of_pos gt]
    have hpow : VExact t.p (t.σ ((t.x/t.y)^n)) t.a := by
      simpa only [z,map_neg,neg_neg] using h.neg
    exact .active _ _ (t.threshold_pow hpow gt) h

omit [Algebra ℚ K] [Algebra.IsQuadraticExtension ℚ K] in
theorem cubic : t.param^3=(1+t.root)/(1-t.root) := by
  have hr : t.r ≠ 0 := by
    intro e
    apply t.value.ne
    exact t.square.symm.trans (by simp [e])
  unfold param root
  split
  · rw [show (-t.U)^3 = -(t.U^3) by ring,t.cube,
      show 1+t.r⁻¹=(t.r+1)/t.r by field_simp,
      show 1-t.r⁻¹= -(1-t.r)/t.r by field_simp; ring,
      div_div_div_cancel_right₀ hr,div_neg_eq_neg_div,add_comm t.r]
  · exact t.cube

def site : Site K where
  p := t.p
  σ := t.σ
  ram := t.ram
  discrete := t.discrete
  μ := t.μ
  mass := t.mass
  w := t.w
  r := t.root
  U := t.param
  z := t.ratio
  j := t.flip
  m := |t.a|
  omega := t.omega
  square := by
    unfold root ratio
    split
    · rw [inv_pow,t.square,map_inv₀]; rfl
    · exact t.square
  cube := t.cubic
  cases := t.shape

omit [Algebra ℚ K] [Algebra.IsQuadraticExtension ℚ K] in
theorem coordinates : first t.flip t.param = 1-t.U ∧
    second t.flip t.w t.param = t.w-t.w^2*t.U := by
  cases h : t.flip <;> simp [first,second,param,h,sub_eq_add_neg]

theorem fits (s : t.site.Choice) {w : ℝ} (hw : (t.site.row s).validWeight w)
    (u : PadicAlgCl t.p) (hu : u ≠ 0) :
    (t.site.flag s w hw).FitsLocal ![u*(1-t.U),u*(t.w-t.w^2*t.U)] := by
  rw [← t.coordinates.1,← t.coordinates.2]
  exact t.site.fits_local s hw u hu

omit [Algebra ℚ K] [Algebra.IsQuadraticExtension ℚ K] in
/-- A local fibre exists for every solution at every finite place.
The choices at different places need not descend from a common global point. -/
theorem at_place [NumberField K] (v : FinPlace K) (hn : 17 ≤ n)
    {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) (eq : x^n+y^n=1) :
    ∃ t : Fibre K n, t.x = x ∧ t.y = y ∧ t.p = v.resPrime.val ∧
      (t.ram = false ↔ v.e = 1) ∧ t.μ = v.place.weight * log v.resPrime.val ∧
      ∀ z, ‖t.σ z‖ = v.abv z := by
  obtain ⟨d,hd⟩ := IsAlgClosed.exists_pow_nat_eq (-3 : PadicAlgCl v.resPrime.val)
    (show 0 < 2 by decide)
  obtain ⟨r,hr⟩ := IsAlgClosed.exists_pow_nat_eq (v.embedding (-(x/y)^n))
    (show 0 < 2 by decide)
  obtain ⟨U,hu⟩ := IsAlgClosed.exists_pow_nat_eq ((1+r)/(1-r)) (show 0 < 3 by decide)
  have hw : ((d-1)/2)^2+(d-1)/2+1=0 := by linear_combination hd/4
  have ram : decide (v.e ≠ 1) = false ↔ v.e = 1 := by simp
  have hμ := mul_nonneg v.place.weight_pos.le
    (Real.log_pos (by exact_mod_cast v.resPrime.property.one_lt : (1:ℝ) < v.resPrime.val)).le
  let f : Fibre K n :=
    { p := v.resPrime.val
      σ := v.embedding
      ram := decide (v.e ≠ 1)
      realizes := ⟨inferInstance,v,rfl,v.norm_embedding,ram⟩
      μ := v.place.weight * log v.resPrime.val
      mass := hμ
      x := x
      y := y
      hn := hn
      hx := hx
      hy := hy
      eq := eq
      w := (d-1)/2
      r := r
      U := U
      omega := hw
      square := hr
      cube := hu }
  exact ⟨f,rfl,rfl,rfl,ram,rfl,v.norm_embedding⟩
end Fibre
end QuadraticFermat.Local
