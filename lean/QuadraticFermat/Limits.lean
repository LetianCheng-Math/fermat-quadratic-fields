import QuadraticFermat.Rows
noncomputable section
open Real Filter Matrix NumberField
open OAI.NumberTheory.Beal.Spectral OAI.NumberTheory.Transcendence.Arith
open scoped Topology Matrix BigOperators
namespace QuadraticFermat.Local

lemma sq_scale (Y : Fin 2 → ℂ) (b : ℂ) :
    sqLength (fun i => b*Y i) = ‖b‖^2 * sqLength Y := by
  simp only [sqLength,← mul_add,norm_mul,mul_pow]
  ring

lemma norm_sum (H : Hexad) :
    ‖H.x‖^2 + ‖H.y‖^2 + ‖H.z‖^2 = √3 := by
  apply Complex.ofReal_injective
  push_cast
  simpa only [Complex.star_def,Complex.conj_mul'] using H.length

lemma unit_length (H : Hexad) (k : Fin 6) : sqLength (H.row k) = 1 := by
  have h1 : H.x+H.y = -H.z := eq_neg_of_add_eq_zero_left H.sum
  have h2 : H.x+H.z = -H.y := by linear_combination H.sum
  have h3 : H.y+H.z = -H.x := by linear_combination H.sum
  rw [sqLength,div_eq_iff (by positivity),one_mul]
  fin_cases k <;> simp [Hexad.row,orbit,h1,h2,h3,add_comm H.y H.x,add_comm H.z H.x,
    add_comm H.z H.y] <;> linarith only [norm_sum H]

lemma phase_length (H : Hexad) (k : Fin 6) {b : ℂ} (e : star b*b=1) :
    sqLength (fun i => b*H.row k i) = 1 := by
  have n := congrArg norm e
  rw [norm_mul,norm_star,norm_one] at n
  rw [sq_scale,unit_length,pow_two,n,mul_one]

lemma Completion.unit {Y : Fin 12 → Fin 2 → ℂ} (C : Completion Y) (k : Fin 12) :
    sqLength (Y k) = 1 := by
  obtain ⟨j,rfl⟩ := C.perm.surjective k
  cases j with
  | inl j =>
    rw [show Y (C.perm (.inl j)) = fun i => C.a j * C.left.row j i from funext (C.l j)]
    exact phase_length _ _ (C.ha _)
  | inr j =>
    rw [show Y (C.perm (.inr j)) = fun i => C.b j * C.right.row j i from funext (C.r j)]
    exact phase_length _ _ (C.hb _)

theorem arch_limit {b : ℕ → ℂ} (hb : ∀ k, b k ≠ 0)
    {Y : Fin 2 → ℂ} (hy : sqLength Y = 1)
    {X : ℕ → Fin 2 → ℂ} (h : ∀ i, Tendsto (fun k => b k*X k i) atTop (𝓝 (Y i))) :
    Tendsto (fun k => archLog (X k) - (-log ‖star (b k)*b k‖/2)) atTop (𝓝 0) := by
  have c : Continuous sqLength := by unfold sqLength; fun_prop
  have t : Tendsto (fun k => sqLength (fun i => b k * X k i)) atTop (𝓝 1) :=
    hy ▸ (c.tendsto Y).comp (tendsto_pi_nhds.mpr h)
  have l := (t.log one_ne_zero).div_const 2
  rw [log_one,zero_div] at l
  apply l.congr'
  filter_upwards [t.eventually_ne one_ne_zero] with k he
  rw [sq_scale] at he
  rw [sq_scale,archLog,log_mul (pow_ne_zero _ (norm_ne_zero_iff.mpr (hb k)))
    (right_ne_zero_of_mul he),norm_mul,norm_star,← pow_two]
  ring

namespace Family
variable {K : Type*} [Field K] [Algebra ℚ K] [Algebra.IsQuadraticExtension ℚ K]
    {E : Type} [Field E] [NumberField E]
    {n p : ℕ} {f : Fin n → Fibre K p} {H : ℝ} (g : Family E f H)
    (s : ∀ i, (f i).site.Choice) (w : Fin n → ℝ)
    (hw : ∀ i, ((f i).site.row (s i)).validWeight (w i))
    (fit : ∀ i, FitsAt (f i) (s i) (w i) (hw i))
    (stable : AllStable (fun i => (f i).site) s w hw)

def scale (k : ℕ) := star (g.b k)*g.b k
def Z (k : ℕ) := -log ‖g.scale k‖/2

omit [Algebra ℚ K] [Algebra.IsQuadraticExtension ℚ K] in
lemma scale_ne (k) : g.scale k ≠ 0 :=
  mul_ne_zero (star_ne_zero.mpr (g.nz k)) (g.nz k)

lemma approaches (σ : E →+* ℂ) :
    Approaches (fun k => g.scale k • (g.input s w hw fit stable k).Xi σ) := by
  simp only [input_Xi]
  exact gram_limit g.small (g.complete σ) (g.approx σ)

lemma jlim :
    Tendsto (fun k => (g.input s w hw fit stable k).j/2 - g.Z k)
      atTop (𝓝 (log 6/2)) := by
  have e (k : ℕ) : (g.input s w hw fit stable k).j/2 - g.Z k =
      𝔼 σ : E →+* ℂ, (log ‖((g.input s w hw fit stable k).Xi σ).det‖/2/2 - g.Z k) := by
    rw [Input.j,Finset.expect_div,Finset.expect_sub_distrib,Fintype.expect_const]
  simp_rw [e]
  apply expect_limit
  intro σ
  exact det_limit _ _ g.scale_ne (g.approaches s w hw fit stable σ)

lemma dlim :
    Tendsto (fun k => totalDelta (g.input s w hw fit stable k) - g.Z k)
      atTop (𝓝 (-H)) := by
  have e (k) : totalDelta (g.input s w hw fit stable k) - g.Z k =
      (𝔼 σ : E →+* ℂ, (archLog (fun i => σ ((g.rows k).A 0 i : E)) - g.Z k)) - H := by
    change rowDelta ((g.rows k).A 0) - _ = _
    rw [Finset.expect_sub_distrib,Fintype.expect_const]
    change _ = archPart ((g.rows k).A 0) - _ - H
    linarith only [g.height k]
  simp_rw [e]
  rw [← zero_sub H]
  apply Tendsto.sub _ tendsto_const_nhds
  apply expect_limit
  intro σ
  exact arch_limit g.nz ((g.complete σ).unit 0) (g.approx σ 0)

lemma slim (i : Fin n) :
    Tendsto (fun k => (g.input s w hw fit stable k).S (g.places i))
      atTop (𝓝 (charge (f i).site.j)) := by
  have e (k : ℕ) : (g.input s w hw fit stable k).flag (g.places i) =
      (f i).site.flag (s i) (w i) (hw i) := g.selected s w hw k i
  simp only [Input.S,e]
  apply expect_limit
  intro σ
  exact fee_limit ((f i).site.flag (s i) (w i) (hw i)) (f i).site.j (s i).direction _ _ g.scale_ne (g.approaches s w hw fit stable σ)

variable [IsGalois ℚ E] [IsTotallyComplex E]

/-- Only here is the external theorem needed. -/
def estimates (g : Family E f H)
    (s : ∀ i, (f i).site.Choice) (w : Fin n → ℝ)
    (hw : ∀ i, ((f i).site.row (s i)).validWeight (w i))
    (fit : ∀ i, FitsAt (f i) (s i) (w i) (hw i))
    (stable : AllStable (fun i => (f i).site) s w hw)
    (sp : SpectralInequality) :
    MatrixEstimates (fun i => (f i).site.row (s i)) w H where
  Z := g.Z
  J := fun k => (g.input s w hw fit stable k).j
  δ := fun k => totalDelta (g.input s w hw fit stable k)
  S := fun k i => (g.input s w hw fit stable k).S (g.places i)
  jlim := g.jlim s w hw fit stable
  dlim := g.dlim s w hw fit stable
  slim := g.slim s w hw fit stable
  raw := fun k => translate (g.input s w hw fit stable k) (sp _) rfl g.places
    (g.selected s w hw k) g.mass (fun q h => (g.unused s w hw k q h).1)
end Family
end QuadraticFermat.Local
