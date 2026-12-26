import QuadraticFermat.BandIntegral
import QuadraticFermat.Assembly

noncomputable section
open Real NumberField Filter
open OAI.NumberTheory.Beal.Spectral OAI.NumberTheory.Transcendence.Arith
open scoped Matrix
namespace QuadraticFermat.Local
variable {E : Type} [Field E] [NumberField E]

lemma finite_delta (x : Fin 2 → 𝓞 E) (hx : x ≠ 0) :
    Function.HasFiniteSupport (fun v : FinPlace E =>
      v.place.weight * delta v (fun i => (x i : E))) := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hx
  have h : (x i : E) ≠ 0 := by simpa using hi
  have fin := Place.eventually_iff_fin.mp (Place.eventually_one h)
  apply (eventually_cofinite.mp fin).subset
  intro v hv e
  have eq : v.abv (x i : E) = 1 := e
  have m : max (v.abv (x 0 : E)) (v.abv (x 1 : E)) = 1 := by
    apply le_antisymm (max_le (v.abv_le_one _) (v.abv_le_one _))
    rw [← eq]
    fin_cases i
    · exact le_max_left ..
    · exact le_max_right ..
  apply hv
  simp [delta,m]

def totalDelta (t : Input E) : ℝ := ∑ᶠ v : FinPlace E, v.place.weight * t.δ v

lemma null_psi {F : Flag} (h : F.Null) : F.psi band = 0 := by
  simp [Flag.psi,h.1,h.2.1,h.2.2]

variable {K : Type*} [Field K] {n : ℕ}
variable {v : Fin n → Site K} {s : ∀ i, (v i).Choice} {w : Fin n → ℝ}
    {hw : ∀ i, ((v i).row (s i)).validWeight (w i)}

/-- Translation of the upstream inequality on the band [1,3).
Outside the chosen places the finite contribution of delta is retained. -/
theorem translate (t : Input E) (bound : t.Bound) (hb : t.band = band)
    (P : Fin n ↪ FinPlace E)
    (matchF : ∀ i, t.flag (P i) = (v i).flag (s i) (w i) (hw i))
    (mass : ∀ i, (P i).place.weight * log (v i).p = (v i).μ)
    (other : ∀ q, q ∉ Set.range P → (t.flag q).Null) :
    4/3*(∑ i, (v i).μ * gain (v i).c (v i).d (w i) (t.S (P i))) + 4/3*totalDelta t ≤
      2/3*(t.j + 2*log 3 + 2*twoTheta) := by
  let g : FinPlace E → ℝ := fun q =>
    q.place.weight * ((t.flag q).psi band - (t.flag q).w * t.S q)
  have supp : Function.support g ⊆ (Finset.univ.map P : Finset (FinPlace E)) := by
    intro q hq
    by_contra bad
    have no : q ∉ Set.range P := by
      rintro ⟨i,rfl⟩
      exact bad (Finset.mem_map.mpr ⟨i,Finset.mem_univ _,rfl⟩)
    exact hq (by simp [g,null_psi (other q no),(other q no).1])
  have gf : Function.HasFiniteSupport g := (Finset.finite_toSet _).subset supp
  have eq : (∑ᶠ q, g q) =
      4/3*(∑ i, (v i).μ * gain (v i).c (v i).d (w i) (t.S (P i))) := by
    rw [finsum_eq_sum_of_support_subset g supp,Finset.sum_map,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    have pe := psi_eq ((v i).flag (s i) (w i) (hw i))
      (c:=(v i).c) (d:=(v i).d) (w:=w i) rfl rfl rfl (v i).log_pos
    unfold g
    rw [matchF i,pe,← mass i]
    change _ * (_ - (w i * log (v i).p) * _) = _
    unfold gain
    ring
  have df : Function.HasFiniteSupport (fun q : FinPlace E => 4/3*(q.place.weight*t.δ q)) :=
    Function.HasFiniteSupport.mul_right (fun _ => 4/3) (finite_delta t.x t.x_ne_zero)
  unfold Input.Bound at bound
  rw [hb,width,length,theta_eq] at bound
  rw [← eq,totalDelta,mul_finsum,← finsum_add_distrib gf df]
  convert bound using 1
  apply congrArg finsum
  funext q
  unfold g
  ring

end QuadraticFermat.Local
