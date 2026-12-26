import QuadraticFermat.Coordinates
import QuadraticFermat.Residue
import QuadraticFermat.Weights
noncomputable section
open OAI.NumberTheory.Beal
namespace QuadraticFermat.Local
variable {p : ℕ} [Fact p.Prime] {x y : PadicAlgCl p} {a b d e : ℝ}

open Place

def kind (p : ℕ) (ram : Bool) : Place :=
  if p=3 then (if ram then threeRamified else Place.three)
  else if ram then (if p=2 then twoRamified else ramified) else ordinary

def step (ram : Bool) : ℝ := if ram then 1/2 else 1
def baseLoss (p : ℕ) (ram : Bool) : ℝ := if ram then 1+v₂ p else 1

lemma minVal (p : ℕ) (ram : Bool) : 17/2 ≤ threshold (kind p ram) := by
  cases ram <;> unfold kind <;> split_ifs <;> norm_num [threshold]

lemma cost_active {m : ℝ} (p : ℕ) (ram j : Bool) :
    let c := m/2 + offset j (kind p ram)
    c ≤ activeC p j m ∧ c-loss (kind p ram) ≤ activeC p j m-(baseLoss p ram+v₂ p) := by
  by_cases h2 : p = 2
  · subst p
    cases ram <;> cases j <;> norm_num [kind,activeC,offset,baseLoss,loss,v₂,v₃] <;> linarith
  by_cases h3 : p = 3
  · subst p
    cases ram <;> cases j <;> norm_num [kind,activeC,offset,baseLoss,loss,v₂,v₃] <;> linarith
  cases ram <;> cases j <;> norm_num [kind,activeC,offset,baseLoss,loss,v₂,v₃,h2,h3]

def penalty (p : ℕ) (ram : Bool) := -2 * allowance (kind p ram)

lemma cost_positive {m : ℝ} (p : ℕ) (ram : Bool) (hm : threshold (kind p ram) ≤ m) :
    let d := min 0 ((m-2*v₂ p)/3-(baseLoss p ram+v₂ p)-v₃ p)
    penalty p ram ≤ min (-(v₃ p/2)) (v₃ p/2 + d) := by
  by_cases h2 : p = 2
  · subst p
    cases ram <;> norm_num [kind,threshold,baseLoss,penalty,allowance,v₂,v₃] at hm ⊢ <;>
      linarith
  by_cases h3 : p = 3
  · subst p
    cases ram <;> norm_num [kind,threshold,baseLoss,penalty,allowance,v₂,v₃] at hm ⊢ <;>
      (try simp only [min_def]) <;> (try split_ifs) <;> linarith
  cases ram <;> norm_num [kind,threshold,baseLoss,penalty,allowance,v₂,v₃,h2,h3] at hm ⊢ <;>
    linarith

lemma cost_units {p : ℕ} (ram : Bool) (hp : p ≠ 2) :
    penalty p ram ≤ -(v₃ p/2) ∧ penalty p ram ≤ (step ram-1) - v₃ p/2 := by
  by_cases h3 : p=3 <;> cases ram <;> norm_num [kind,penalty,allowance,step,v₃,hp,h3]

variable {K : Type*} [Field K] [Algebra ℚ K] [Algebra.IsQuadraticExtension ℚ K]
variable {σ : K →+* PadicAlgCl p} {ram : Bool}

/-- Arithmetic data, with no jet estimates among the fields. -/
structure Environment (σ : K →+* PadicAlgCl p) (ram : Bool) : Prop where
  residue : Residue σ (step ram)
  discrete : ram = false → ∀ z : K, ∀ r : ℝ, 0 ≤ r → VExact p (σ z) r → ∃ n : ℕ, r = n

theorem base_element (E : Environment σ ram) (z : K) (hz : VExact p (σ z) a)
    (ha : 0 ≤ a) : JExact (σ z) a (a-baseLoss p ram) := by
  cases ram
  · obtain ⟨n,hn⟩ := E.discrete rfl z a ha hz
    exact unramified_scaled σ E.residue z hz n hn
  · exact embedded σ z hz

theorem active_input {U Z w : PadicAlgCl p} {m : ℝ}
    (E : Environment σ ram) (hw : w^2+w+1=0)
    (hm : threshold (kind p ram) ≤ m) (z : K) (he : Z^2 = σ z)
    (hz : VExact p (σ z) m) (eq : U^3=(1+Z)/(1-Z)) (j : Bool) :
    let c := m/2 + offset j (kind p ram)
    ∃ i : Fin 6, (Basis.flag i).cost = (if j then 3 else 1) ∧
    (Basis.flag i).Fits (first j U) (second j w U) c (c-loss (kind p ram)) := by
  have hm' := (minVal p ram).trans hm
  have base := base_element E z hz (by linarith)
  rw [← he] at base
  have hj := base.of_pow (by simpa using two (p:=p) : VExact p ((2:ℕ):PadicAlgCl p) (v₂ p))
  push_cast at hj
  rw [sub_sub] at hj
  have hl : 1 ≤ baseLoss p ram+v₂ p := by unfold baseLoss; split <;> linarith [v₂nn p]
  have hu : baseLoss p ram+v₂ p ≤ 3 := by
    have : v₂ p ≤ 1 := by unfold v₂; split <;> norm_num
    unfold baseLoss; split <;> linarith
  obtain ⟨i,hc,hi⟩ := active_basis hw hm' hl hu hj eq j
  have h := cost_active (m:=m) p ram j
  exact ⟨i,hc,hi.weaken h.1 h.2⟩

end QuadraticFermat.Local
