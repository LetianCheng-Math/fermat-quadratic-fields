import QuadraticFermat.Site
import OAI.NumberTheory.Beal.Spectral

noncomputable section
namespace QuadraticFermat.Local
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Spectral Real
open OAI.NumberTheory.Transcendence.Arith
open scoped Matrix

variable {K : Type*} [Field K] (t : Site K) (s : t.Choice)

lemma Site.weight_nonneg {w : ℝ} (hw : (t.row s).validWeight w) : 0 ≤ w := by
  apply le_trans _ hw.1
  simp only [Row.B, Row.C, Site.row]
  by_cases h : t.j = true <;> simp [h] <;> linarith [t.range.2.2]

lemma Site.log_pos : 0 < log t.p :=
  Real.log_pos (by exact_mod_cast t.prime.out.one_lt)

def Site.flag (w : ℝ) (hw : (t.row s).validWeight w) : Flag where
  mat := !![s.basis.u,s.basis.v; s.basis.r,s.basis.s]
  det := by simpa [Matrix.det_fin_two] using s.basis.det
  w := w * log t.p
  c := t.c * log t.p
  d := t.d * log t.p
  w_nonneg := mul_nonneg (t.weight_nonneg s hw) t.log_pos.le
  c_nonneg := mul_nonneg t.range.1 t.log_pos.le
  d_le := mul_le_mul_of_nonneg_right t.range.2.1 t.log_pos.le

/-- The actual FitsLocal predicate of the pinned spectral interface.
The common scalar includes any clearing of denominators. -/
theorem Site.fits_local {w : ℝ} (hw : (t.row s).validWeight w)
    (u : PadicAlgCl t.p) (hu : u ≠ 0) :
    (t.flag s w hw).FitsLocal ![u*t.X,u*t.Y] := by
  have hf := s.fits.scale hu
  unfold Flag.FitsLocal
  change s.basis.den (u*t.X) (u*t.Y) ≠ 0 ∧
    JBound (s.basis.num (u*t.X) (u*t.Y) / s.basis.den (u*t.X) (u*t.Y))
      (t.c*log t.p/log t.p) (t.d*log t.p/log t.p)
  rwa [mul_div_cancel_right₀ _ t.log_pos.ne',mul_div_cancel_right₀ _ t.log_pos.ne']

/-- Conversion once the global row is identified under the place embedding. -/
theorem fits_of_embedding {E : Type} [Field E] [NumberField E] (v : FinPlace E)
    (F : Flag) (z : Fin 2 → E) (h : F.FitsLocal (fun i => v.embedding (z i))) :
    F.Fits v z := by
  have ep : v.embedding (F.pivot z) = F.pivot (fun i => v.embedding (z i)) := by
    simp only [Flag.pivot, map_sub,map_mul,map_intCast]
  have en : v.embedding (F.cross z) = F.cross (fun i => v.embedding (z i)) := by
    simp only [Flag.cross, map_sub,map_mul,map_intCast]
  refine ⟨fun hz => h.1 (by rw [← ep,hz,map_zero]), ?_⟩
  rw [Flag.slope,map_div₀,en,ep]
  exact h.2

end QuadraticFermat.Local
