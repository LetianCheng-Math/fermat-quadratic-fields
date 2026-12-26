import QuadraticFermat.Phases

open NumberField QuadraticFermat.Local
namespace QuadraticFermat.Arithmetic
variable {K : Type*} [Field K] [NumberField K] [Algebra.IsQuadraticExtension ℚ K]
variable {p : ℕ} {x y : K} {t : Triple p x y}
variable {E : Type} [Field E] [NumberField E]

theorem two_values (ι : K →+* E) (a : K) :
    ∃ g : Gal(E/ℚ), ∀ h : Gal(E/ℚ), h (ι a) = ι a ∨ h (ι a) = g (ι a) := by
  by_cases u : ∀ h : Gal(E/ℚ), h (ι a) = ι a
  · exact ⟨1,fun h => .inl (u h)⟩
  push Not at u
  obtain ⟨g,hg⟩ := u
  refine ⟨g,fun h => ?_⟩
  let σ : E →+* ℂ := Classical.choice inferInstance
  let e := (RingHom.equivRatAlgHom K ℂ).trans (embeddings K).symm
  let G := σ.comp (g.toRingEquiv.toRingHom.comp ι)
  let H := σ.comp (h.toRingEquiv.toRingHom.comp ι)
  have ne : e G ≠ e (σ.comp ι) := fun a1 => hg
    (σ.injective (congrArg (fun f : K →+* ℂ => f a) (e.injective a1)))
  have : e H = e (σ.comp ι) ∨ e H = e G := by omega
  rcases this with l|l
  · exact .inl (σ.injective (congrArg (fun f : K →+* ℂ => f a) (e.injective l)))
  · exact .inr (σ.injective (congrArg (fun f : K →+* ℂ => f a) (e.injective l)))

namespace CoverPoint
variable (q : CoverPoint E t)

omit [Algebra.IsQuadraticExtension ℚ K] in
theorem triangle :
    ∃ T : Triangle E, T.invariant = q.ι ((t.a/t.b)^p) ∧
      ∃ d : E, d ≠ 0 ∧ ∀ i, T.line 0 i = d*q.row i := by
  have hr : 1-q.r ≠ 0 := by
    intro h
    have r := (sub_eq_zero.mp h).symm
    have e := q.square
    rw [r,one_pow,← map_one q.ι] at e
    have f := q.ι.injective e
    rw [div_pow,← neg_div] at f
    have he := (eq_div_iff (pow_ne_zero _ t.nb)).mp f
    exact pow_ne_zero p t.nc (by linear_combination t.eq - he)
  have hu : q.u ≠ 0 := fun e => hr (by rw [← q.left,e]; norm_num)
  let U := q.v/q.u
  have hU : U^3=(1+q.r)/(1-q.r) := by rw [show U=q.v/q.u from rfl,div_pow,q.left,q.right]
  have hp : Cover.s U * Cover.t q.w U * Cover.u q.w U ≠ 0 := by
    rw [Cover.product q.omega,hU]
    intro bad
    have h := (eq_div_iff hr).mp (sub_eq_zero.mp bad)
    exact q.r_ne (by linear_combination -h/2)
  obtain ⟨hd,he⟩ := Cover.value (B:=q.ι ((t.a/t.b)^p)) (C:=1) q.omega
    (by rw [q.square,map_neg,div_one]) hr hU
  let T : Triangle E := ⟨_,_,_,Cover.zero_sum q.omega U,hp,hd⟩
  have ha : Cover.s U ≠ 0 := T.first 0
  have a : q.u-q.v ≠ 0 := by
    intro e
    apply ha
    rw [Cover.s,show U=q.v/q.u from rfl,← sub_eq_zero.mp e,div_self hu,sub_self]
  refine ⟨T,he.trans (div_one _),(q.u-q.v)⁻¹,inv_ne_zero a,?_⟩
  intro i
  fin_cases i
  · exact (inv_mul_cancel₀ a).symm
  change Cover.t q.w U / Cover.s U = (q.u-q.v)⁻¹ * (q.w*q.u-q.w^2*q.v)
  apply (div_eq_iff ha).mpr
  unfold Cover.s Cover.t U
  field_simp

include q in
theorem approximation : Nonempty (Approximation E t) := by
  obtain ⟨T,he,h0⟩ := q.triangle
  obtain ⟨g,hg⟩ := two_values q.ι ((t.a/t.b)^p)
  let U := T.map g
  have z : T.both U 0 = T.line 0 := by
    rw [show (0:Fin 12) = (finSumFinEquiv : (Fin 6 ⊕ Fin 6) ≃ Fin 12) (.inl (0:Fin 6)) from rfl]
    simp [Triangle.both]
  refine integral_rows q (T.both U) ?_ (by rwa [z]) ?_
    (fun σ => Classical.choice (T.completion σ U))
  · intro j
    unfold Triangle.both
    cases (finSumFinEquiv : (Fin 6 ⊕ Fin 6) ≃ Fin 12).symm j with
    | inl i => exact T.nz i
    | inr i => exact U.nz i
  intro h
  rw [z,← T.map_zero h]
  rcases hg h with a|a
  · obtain ⟨i,hi⟩ := T.covers (T.map h) (by rw [T.map_invariant,he,a])
    exact ⟨(finSumFinEquiv : (Fin 6 ⊕ Fin 6) ≃ Fin 12) (.inl i),by simpa [Triangle.both] using hi⟩
  · obtain ⟨i,hi⟩ := U.covers (T.map h) (by
      unfold U
      rw [T.map_invariant,T.map_invariant,he,a])
    exact ⟨(finSumFinEquiv : (Fin 6 ⊕ Fin 6) ≃ Fin 12) (.inr i),by simpa [Triangle.both] using hi⟩

end CoverPoint
end QuadraticFermat.Arithmetic
