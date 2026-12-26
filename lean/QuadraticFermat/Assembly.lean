import QuadraticFermat.Signed
import QuadraticFermat.Normalize

noncomputable section
namespace QuadraticFermat
open Real Local
open scoped Matrix

variable {K : Type*} [Field K]

def Local.Site.discCost (t : Site K) : ℝ :=
  if t.ram then (if t.p=2 then 2 else 1) else 0
def Local.Site.threeCost (t : Site K) : ℝ := if t.p=3 then 1 else 0
def Local.Site.B (t : Site K) : ℝ := if t.j then 0 else t.m
def Local.Site.C (t : Site K) : ℝ := if t.j then t.m else 0

theorem allowance_eq (t : Site K) :
    allowance t.place = t.discCost/4 + 0.52*t.threeCost := by
  simp only [Site.place, kind, Site.discCost, Site.threeCost]
  split_ifs <;> norm_num [allowance]
  omega

variable [Algebra ℚ K] [Algebra.IsQuadraticExtension ℚ K]

theorem Local.Fibre.masses {p : ℕ} (t : Fibre K p) :
    t.site.B = max t.a 0 ∧ t.site.C = max (-t.a) 0 := by
  change (if t.flip then 0 else |t.a|) = _ ∧ (if t.flip then |t.a| else 0) = _
  by_cases h : t.a < 0
  · simp [Fibre.flip,h,abs_of_neg h,max_eq_right h.le,max_eq_left (neg_nonneg.mpr h.le)]
  · have ha := le_of_not_gt h
    simp [Fibre.flip,h,abs_of_nonneg ha,max_eq_left ha,max_eq_right (neg_nonpos.mpr ha)]

/-- Fits on the original cover point, for every nonzero rescaling. -/
def FitsAt {p : ℕ} (t : Fibre K p) (s : t.site.Choice) (w : ℝ)
    (hw : (t.site.row s).validWeight w) :=
  ∀ u : PadicAlgCl t.p, u ≠ 0 →
    (t.site.flag s w hw).FitsLocal ![u*(1-t.U),u*(t.w-t.w^2*t.U)]

/-- This structure isolates the remaining global constructions. Neither the
jet bounds, the sum of local losses, nor the stability margin is an input. -/
structure GlobalData (K : Type*) [Field K] [Algebra ℚ K]
    [Algebra.IsQuadraticExtension ℚ K] (p : ℕ) (h D : ℝ) where
  size : ℕ
  fibre : Fin size → Fibre K p
  star : ℝ
  lift : Lift p h star
  B : p*h-log 2 ≤ ∑ i, (fibre i).site.μ * (fibre i).site.B
  C : p*h-h-log 2 ≤ ∑ i, (fibre i).site.μ * (fibre i).site.C
  disc : (∑ i, (fibre i).site.μ * (fibre i).site.discCost) ≤ D
  three : (∑ i, (fibre i).site.μ * (fibre i).site.threeCost) ≤ log 3
  product : ∀ (s : ∀ i, (fibre i).site.Choice) (a : Fin 6), ∃ l : Fin size → ℝ,
    (∀ i, 0 ≤ l i) ∧ (∀ i, (s i).i = a → (fibre i).site.c ≤ l i) ∧
      (∑ i, (fibre i).site.μ*l i) ≤ star + charge (decide (3 ≤ a.val))
  matrices : ∀ (s : ∀ i, (fibre i).site.Choice) (w : Fin size → ℝ)
    (hw : ∀ i, ((fibre i).site.row (s i)).validWeight (w i)),
    (∀ i, FitsAt (fibre i) (s i) (w i) (hw i)) →
    AllStable (fun i => (fibre i).site) s w hw →
    Nonempty (MatrixEstimates (fun i => (fibre i).site.row (s i)) w star)

variable {p : ℕ} {h D : ℝ} (g : GlobalData K p h D)

abbrev GlobalData.v (i : Fin g.size) := (g.fibre i).site

theorem GlobalData.error :
    (∑ i, (g.v i).μ * allowance (g.v i).place) ≤ D/4+0.52*log 3 := by
  have eq (i : Fin g.size) :
      (g.v i).μ * allowance (g.v i).place =
      ((g.v i).μ * (g.v i).discCost)/4 + 0.52*((g.v i).μ*(g.v i).threeCost) := by
    rw [allowance_eq]; ring
  simp only [eq,Finset.sum_add_distrib,← Finset.sum_div,← Finset.mul_sum]
  linarith only [g.disc,g.three]

theorem GlobalData.concentration (s : ∀ i, (g.v i).Choice) (a : Fin 6) :
    (∑ i, if (s i).i=a then (g.v i).μ * (g.v i).c else 0) ≤ g.star + charge true := by
  obtain ⟨l,hn,hc,hs⟩ := g.product s a
  have bound : charge (decide (3 ≤ a.val)) ≤ charge true := by
    cases decide (3 ≤ a.val) <;> norm_num [charge]
    linarith [log_three_gt_d9]
  apply le_trans _ (hs.trans (add_le_add le_rfl bound))
  apply Finset.sum_le_sum
  intro i _
  split
  · next e => exact mul_le_mul_of_nonneg_left (hc i e) (g.v i).mass
  · exact mul_nonneg (g.v i).mass (hn i)

/-- Construct the input of the numerical comparison from arithmetic places. -/
def GlobalData.comparison : Comparison p h D :=
  let s := fun i => Classical.choice (g.v i).exists_choice
  { size := g.size
    v := fun i => (g.v i).row (s i)
    star := g.star
    B := g.B
    C := g.C
    error := g.error
    lift := g.lift
    concentration := g.concentration s
    matrices := fun w hw stable => g.matrices s w hw
      (fun i => (g.fibre i).fits (s i) (hw i))
      (signed_stability g.v s w hw stable) }

end QuadraticFermat
