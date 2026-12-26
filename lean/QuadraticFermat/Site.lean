import QuadraticFermat.ZeroFlags
import QuadraticFermat.Frobenius
import QuadraticFermat.Height

noncomputable section
open OAI.NumberTheory.Beal
namespace QuadraticFermat.Local

variable {p : ℕ} [Fact p.Prime] {K : Type*} [Field K]

def Discrete (σ : K →+* PadicAlgCl p) : Prop :=
  ∀ z : K, ∀ r : ℝ, 0 ≤ r → VExact p (σ z) r → ∃ n : ℕ, r = n

/-- The three local cases, recorded before choosing coordinates or jets.
If C has the positive valuation, r and U here denote 1/r and -U in
the original coordinates. -/
inductive Shape (σ : K →+* PadicAlgCl p) (ram : Bool) (r : PadicAlgCl p)
    (z : K) : Bool → ℝ → Prop where
  | active (j : Bool) (m : ℝ) (hm : threshold (kind p ram) ≤ m)
      (hz : VExact p (σ z) m) : Shape σ ram r z j m
  | positive (mA : ℝ) (hm : threshold (kind p ram) ≤ mA)
      (hz : VExact p (σ z) 0) (ha : VExact p (1-r^2) mA) : Shape σ ram r z false 0
  | units (hz : VExact p (σ z) 0) (ha : VExact p (1-r^2) 0) : Shape σ ram r z false 0

structure Site (K : Type*) [Field K] where
  p : ℕ
  [prime : Fact p.Prime]
  σ : K →+* PadicAlgCl p
  ram : Bool
  discrete : ram = false → Discrete σ
  μ : ℝ
  mass : 0 ≤ μ
  w : PadicAlgCl p
  U : PadicAlgCl p
  r : PadicAlgCl p
  z : K
  j : Bool
  m : ℝ
  omega : w^2+w+1=0
  square : r^2=σ z
  cube : U^3=(1+r)/(1-r)
  cases : Shape σ ram r z j m

attribute [instance] Site.prime

namespace Site
variable (t : Site K)

def place := kind t.p t.ram
def c := if t.m=0 then 0 else t.m/2+offset t.j t.place
def d := if t.m=0 then penalty t.p t.ram else t.c-loss t.place
def X := first t.j t.U
def Y := second t.j t.w t.U

structure Choice where
  i : Fin 6
  basis : Basis
  sameU : basis.u = (Basis.flag i).u
  sameV : basis.v = (Basis.flag i).v
  direction : basis.cost = if t.j then 3 else 1
  fits : basis.Fits t.X t.Y t.c t.d

theorem size : t.m = 0 ∨ threshold t.place ≤ t.m := by
  have hs := t.cases
  generalize t.j = j at hs
  generalize t.m = m at hs ⊢
  cases hs with
  | active _ _ hm _ => exact .inr hm
  | positive | units => exact .inl rfl

theorem range : 0 ≤ t.c ∧ t.d ≤ t.c ∧ 0 ≤ t.m := by
  have hm := t.size
  have low : 17/2 ≤ threshold t.place := minVal t.p t.ram
  have ho : -3/2 ≤ offset t.j t.place := by
    cases t.place <;> cases t.j <;> norm_num [offset]
  have hl : 0 ≤ loss t.place := by cases t.place <;> norm_num [loss]
  have ha : 0 ≤ allowance t.place := by cases t.place <;> norm_num [allowance]
  by_cases e : t.m=0
  · have he : t.d = -2*allowance t.place := by simp [d,e,place,penalty]
    rw [he,c,ite_eq_left e,e]
    exact ⟨le_rfl,by linarith,le_rfl⟩
  · have := hm.resolve_left e
    simp only [d,c,ite_eq_right e]
    exact ⟨by linarith,by linarith,by linarith⟩

def row (s : t.Choice) : Row where
  r := t.place
  j := t.j
  dir := s.i
  μ := t.μ
  m := t.m
  c := t.c
  d := t.d
  nonneg := t.mass
  valid := by
    by_cases h : t.m=0
    · have hc : t.c = 0 := ite_eq_left h
      exact .inl ⟨h,hc,t.range.2.1.trans_eq hc,by simp [d,h,penalty,place]⟩
    · exact .inr ⟨t.size.resolve_left h,by simp [c,h],by simp [d,c,h]⟩

variable [Algebra ℚ K] [Algebra.IsQuadraticExtension ℚ K]

theorem environment : Environment t.σ t.ram := by
  refine ⟨residue_bound _ _ ?_,t.discrete⟩
  intro z a ha hpos
  cases hr : t.ram
  · obtain ⟨n,rfl⟩ := t.discrete hr z a hpos.le ha
    have hn : 0 < n := by exact_mod_cast hpos
    change (1:ℝ) ≤ n
    exact_mod_cast hn
  · exact half_step t.σ z ha hpos
end Site

variable [Algebra ℚ K] [Algebra.IsQuadraticExtension ℚ K]

theorem choose_flag {σ : K →+* PadicAlgCl p} {ram j : Bool} {m : ℝ}
    {w r U : PadicAlgCl p} {z : K}
    (E : Environment σ ram) (hw : w^2+w+1=0) (he : r^2=σ z)
    (eq : U^3=(1+r)/(1-r)) (hs : Shape σ ram r z j m) :
    let c := if m=0 then 0 else m/2+offset j (kind p ram)
    let d := if m=0 then penalty p ram else c-loss (kind p ram)
    ∃ (i : Fin 6) (b : Basis), b.u = (Basis.flag i).u ∧ b.v = (Basis.flag i).v ∧
      b.cost=(if j then 3 else 1) ∧ b.Fits (first j U) (second j w U) c d := by
  cases hs with
  | active j m hm hz =>
    have hn : m ≠ 0 := by linarith [minVal p ram]
    obtain ⟨i,cost,h⟩ := active_input E hw hm z he hz eq j
    exact ⟨i,Basis.flag i,rfl,rfl,cost,by simpa only [ite_eq_right hn] using h⟩
  | positive m hm hz ha =>
    exact ⟨1,std,rfl,rfl,by decide,by simpa [first,second] using positive_input E hw hm z he hz ha eq⟩
  | units hz ha =>
    have hr : VExact p r 0 := by rw [← he] at hz; simpa using hz.of_pow (by decide)
    have vp := VExact.one.bound.add hr.bound
    have vm := VExact.one.bound.sub hr.bound
    rw [show 1-r^2=(1-r)*(1+r) by ring] at ha
    have h1 := exact_unit_of_product vm vp ha
    have h2' := exact_unit_of_product vp vm (by rw [mul_comm]; exact ha)
    rcases units_input E hw z he hz h1 h2' eq with h|h
    · exact ⟨1,std,rfl,rfl,by decide,by simpa [first,second] using h⟩
    · exact ⟨0,Basis.flag 0,rfl,rfl,by decide,by simpa [first,second] using h⟩

theorem Site.exists_choice (t : Site K) : Nonempty t.Choice := by
  obtain ⟨i,b,hu,hv,hc,hf⟩ := choose_flag t.environment t.omega t.square t.cube t.cases
  exact ⟨⟨i,b,hu,hv,hc,hf⟩⟩

end QuadraticFermat.Local
