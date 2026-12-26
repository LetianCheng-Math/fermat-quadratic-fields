import QuadraticFermat.Realization

noncomputable section
open Real Filter NumberField QuadraticFermat.Local
open scoped Topology BigOperators
namespace QuadraticFermat.Arithmetic
variable {E : Type} [Field E] [NumberField E]

private lemma dense_seq {X Y : Type*} [TopologicalSpace Y] [FrechetUrysohnSpace Y]
    {f : X → Y} (h : DenseRange f) (y : Y) :
    ∃ a : ℕ → X, Tendsto (fun k => f (a k)) atTop (𝓝 y) := by
  obtain ⟨b,hb,limit⟩ := mem_closure_iff_seq_limit.mp (h y)
  choose a ha using hb
  exact ⟨a,by simp_rw [ha]; exact limit⟩

open scoped Classical in
lemma indicator (v : InfinitePlace E) :
    ∃ a : ℕ → E, ∀ σ : E →+* ℂ,
      Tendsto (fun k => σ (a k)) atTop (𝓝 (if InfinitePlace.mk σ = v then 1 else 0)) := by
  let y (w : InfinitePlace E) : WithAbs w.1 := if w=v then 1 else 0
  obtain ⟨a,ha⟩ := dense_seq (InfinitePlace.denseRange_algebraMap_pi E) y
  refine ⟨a,fun σ => ?_⟩
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have h := tendsto_iff_norm_sub_tendsto_zero.mp (tendsto_pi_nhds.mp ha (InfinitePlace.mk σ))
  unfold y at h
  split_ifs at h ⊢
  · simp only [WithAbs.norm_eq_apply_ofAbs] at h
    simp_rw [← map_one σ,← map_sub]
    exact h
  · simp only [sub_zero,WithAbs.norm_eq_apply_ofAbs] at h
    simp only [sub_zero]
    exact h

theorem simultaneous (x : InfinitePlace E → ℝ) :
    ∃ a : ℕ → E, ∀ σ : E →+* ℂ, Tendsto (fun k => σ (a k)) atTop
      (𝓝 (x (InfinitePlace.mk σ) : ℂ)) := by
  classical
  choose u hu using fun v : InfinitePlace E => indicator v
  choose c hc using fun v : InfinitePlace E =>
    dense_seq (Rat.denseRange_cast (𝕜:=ℝ)) (x v)
  refine ⟨fun k => ∑ v, (c v k:E) * u v k, fun σ => ?_⟩
  have h (v : InfinitePlace E) (_ : v ∈ Finset.univ) :=
    ((Complex.continuous_ofReal.tendsto _).comp (hc v)).mul (hu v σ)
  have hh := tendsto_finsetSum Finset.univ h
  simpa [Function.comp_def,map_sum,map_mul,mul_ite] using hh

/-- Reciprocal of the metric length, independent of the choice of embedding
above the infinite place. -/
def factor (X : Fin 2 → E) (σ : E →+* ℂ) : ℂ :=
  ((Real.sqrt (sqLength (fun i => σ (X i))))⁻¹ : ℝ)

lemma scalar_seq (X : Fin 2 → E) :
    ∃ a : ℕ → E, ∀ σ : E →+* ℂ,
      Tendsto (fun k => σ (a k)) atTop (𝓝 (factor X σ)) := by
  let x (v : InfinitePlace E) : ℝ :=
    (√((v (X 0)^2 + v (X 1)^2 + v (X 0+X 1)^2)/√3))⁻¹
  obtain ⟨a,ha⟩ := simultaneous x
  refine ⟨a, fun σ => ?_⟩
  unfold factor sqLength
  rw [← map_add]
  exact ha σ


omit [NumberField E] in
lemma factor_ne {X : Fin 2 → E} (hx : X ≠ 0) (σ : E →+* ℂ) : factor X σ ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (inv_ne_zero (Real.sqrt_pos.mpr
    (CoverPoint.length_pos hx σ)).ne')

/-- Averaging over the automorphisms enforces exact equivariance at every
stage, even when a direction has a nontrivial stabilizer. -/
theorem equivariant :
    ∃ a : (Fin 2 → E) → ℕ → E,
      (∀ X k, a X k ≠ 0) ∧
      (∀ (g : Gal(E/ℚ)) X k, g (a X k) = a (g ∘ X) k) ∧
      ∀ (X : Fin 2 → E), X ≠ 0 → ∀ σ : E →+* ℂ,
        Tendsto (fun k => σ (a X k)) atTop (𝓝 (factor X σ)) := by
  classical
  choose b hb using fun X : Fin 2 → E => scalar_seq X
  let N := Fintype.card Gal(E/ℚ)
  have hn : N ≠ 0 := Fintype.card_ne_zero
  let u (X : Fin 2 → E) (k : ℕ) (g : Gal(E/ℚ)) := g (b (g.symm ∘ X) k)
  let c (X : Fin 2 → E) (k : ℕ) := (∑ g, u X k g) / (N:E)
  have hg (g : Gal(E/ℚ)) (X : Fin 2 → E) (k : ℕ) : g (c X k) = c (g ∘ X) k := by
    unfold c
    rw [map_div₀,map_sum,map_natCast,← Equiv.sum_comp (Equiv.mulLeft g) (u (g ∘ X) k)]
    congr 1
    refine Finset.sum_congr rfl (fun j _ => ?_)
    have e : (g*j).symm ∘ (g ∘ X) = j.symm ∘ X := by
      funext i
      change j.symm (g.symm (g (X i))) = _
      rw [g.symm_apply_apply]; rfl
    change g (u X k j) = u (g ∘ X) k (g*j)
    unfold u
    rw [e]
    rfl
  have hc (X : Fin 2 → E) (σ : E →+* ℂ) :
      Tendsto (fun k => σ (c X k)) atTop (𝓝 (factor X σ)) := by
    have h (g : Gal(E/ℚ)) (_ : g ∈ Finset.univ) :
        Tendsto (fun k => σ (u X k g)) atTop (𝓝 (factor X σ)) := by
      have z := hb (g.symm ∘ X) (σ.comp g.toRingEquiv.toRingHom)
      have e : factor (g.symm ∘ X) (σ.comp g.toRingEquiv.toRingHom) = factor X σ := by
        simp [factor]
      rw [e] at z
      exact z
    have l := (tendsto_finsetSum Finset.univ h).div_const (N:ℂ)
    have ne : (N:ℂ) ≠ 0 := by exact_mod_cast hn
    simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at l
    rw [show (Fintype.card Gal(E/ℚ):ℂ) * factor X σ / N = factor X σ from
      mul_div_cancel_left₀ _ ne] at l
    simpa only [c,map_div₀,map_natCast,map_sum] using l
  refine ⟨fun X k => if c X k=0 then 1 else c X k, ?_, ?_, ?_⟩
  · intro X k; dsimp only; split <;> simp [*]
  · intro g X k
    simp only [← hg,map_eq_zero_iff _ g.injective]
    split <;> simp
  intro X hx σ
  apply (hc X σ).congr'
  filter_upwards [(hc X σ).eventually_ne (factor_ne hx σ)] with k hk
  rw [ite_eq_right ((map_ne_zero σ).mp hk)]

end QuadraticFermat.Arithmetic
