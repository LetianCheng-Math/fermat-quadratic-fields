import QuadraticFermat.Envelope

noncomputable section
open Real NumberField QuadraticFermat.Local
open OAI.NumberTheory.Beal.Spectral
open OAI.NumberTheory.Transcendence.Arith hiding Emb
open scoped Matrix
namespace QuadraticFermat.Arithmetic.CoverPoint
variable {K : Type*} [Field K] [NumberField K] {x y : K} {p : ℕ}
variable {E : Type} [Field E] [NumberField E] {t : Triple p x y} (q : CoverPoint E t)

/-- A single embedding of the global radicals supplies all local choices. -/
theorem fibre_at (hp : 17 ≤ p) (ho : Odd p) (v : FinPlace E) :
    ∃ f : Fibre K p, f.p = v.resPrime.val ∧ f.μ = v.place.weight * log f.p ∧
      v.abv (q.r^2) = ‖f.σ f.z‖ ∧
      ∀ A : Fin 2 → 𝓞 E, (∃ d : E, d ≠ 0 ∧ ∀ i, (A i:E) = d*q.row i) →
        Matches f v A := by
  let X := -t.a/t.c
  let Y := -t.b/t.c
  have hX : X ≠ 0 := div_ne_zero (neg_ne_zero.mpr t.na) t.nc
  have hY : Y ≠ 0 := div_ne_zero (neg_ne_zero.mpr t.nb) t.nc
  have eq : X^p+Y^p=1 := by
    rw [show X = -t.a/t.c from rfl, show Y = -t.b/t.c from rfl,div_pow,div_pow,
      ho.neg_pow,ho.neg_pow,← add_div,div_eq_iff (pow_ne_zero _ t.nc)]
    linear_combination -t.eq
  have sq : q.r^2 = q.ι (-(X/Y)^p) := by
    rw [q.square,show X/Y=t.a/t.b by unfold X Y; rw [div_div_div_cancel_right₀ t.nc,neg_div_neg_eq]]
  have hu : q.u ≠ 0 := by
    intro h
    have l := q.left
    rw [h,zero_pow (by decide)] at l
    have r := (sub_eq_zero.mp l.symm).symm
    have bad : 1 = -(X/Y)^p := by
      apply q.ι.injective
      rw [← sq,r,map_one,one_pow]
    rw [div_pow,← neg_div] at bad
    have := (eq_div_iff (pow_ne_zero _ hY)).mp bad
    exact one_ne_zero (α:=K) (by linear_combination this-eq)
  let σ := v.embedding.comp q.ι
  let base := v.comap q.ι
  have hr : Realizes K v.resPrime.val σ (decide (base.e ≠ 1)) := by
    refine ⟨base,by simp [base],?_,by simp⟩
    intro z
    simp [σ,base]
  let f : Fibre K p :=
    { p := v.resPrime.val
      σ := σ
      ram := decide (base.e ≠ 1)
      realizes := ⟨inferInstance,hr⟩
      μ := v.place.weight * log v.resPrime.val
      mass := mul_nonneg v.place.weight_pos.le
        (Real.log_pos (by exact_mod_cast v.resPrime.property.one_lt : (1:ℝ) < v.resPrime.val)).le
      x := X
      y := Y
      hn := hp
      hx := hX
      hy := hY
      eq := eq
      w := v.embedding q.w
      r := v.embedding q.r
      U := v.embedding (q.v/q.u)
      omega := by simpa using congrArg v.embedding q.omega
      square := by rw [← map_pow,sq]; rfl
      cube := by rw [← map_pow,div_pow,q.right,q.left,map_div₀,map_add,map_sub,map_one] }
  refine ⟨f,rfl,rfl,?_,?_⟩
  · change _ = ‖v.embedding (q.ι (-(X/Y)^p))‖
    rw [← sq,v.norm_embedding]
  rintro A ⟨d,hd,ha⟩
  refine ⟨v.embedding (d*q.u),(map_ne_zero _).mpr (mul_ne_zero hd hu),?_⟩
  change AtPrime.mk _ (fun i => v.embedding (A i : E)) =
    AtPrime.mk _ ![v.embedding (d*q.u)*(1-v.embedding (q.v/q.u)),
      v.embedding (d*q.u)*(v.embedding q.w-v.embedding q.w^2*v.embedding (q.v/q.u))]
  congr 1
  funext i
  rw [ha]
  have hn := (map_ne_zero v.embedding).mpr hu
  fin_cases i <;> simp [row] <;> field_simp


def ordinaryAt (v : FinPlace E) := v.abv (q.r^2) = 1 ∧ v.abv (3:E) = 1 ∧
    v.abv (discr K:E) = 1

lemma support : ∃ n : ℕ, 0 < n ∧ ∃ P : Fin n ↪ FinPlace E,
    ∀ v, v ∉ Set.range P → q.ordinaryAt v := by
  classical
  have a {z : E} (hz : z ≠ 0) : ∀ᶠ v : FinPlace E in Filter.cofinite, v.abv z = 1 :=
    OAI.NumberTheory.Transcendence.Arith.Place.eventually_iff_fin.mp
      (OAI.NumberTheory.Transcendence.Arith.Place.eventually_one hz)
  have S : Set.Finite {v | ¬ q.ordinaryAt v} :=
    Filter.eventually_cofinite.mp ((a (pow_ne_zero 2 q.r_ne)).and
      ((a (by norm_num : (3:E) ≠ 0)).and (a (show (discr K:E) ≠ 0 by
        exact_mod_cast discr_ne_zero K))))
  have T : {v | ¬ q.ordinaryAt v}.Nonempty := by
    by_contra bad
    have h (v : FinPlace E) : v.abv (3:E) = 1 := by
      exact (show q.ordinaryAt v by by_contra c; exact bad ⟨v,c⟩).2.1
    have e := product_formula (3:E)
    have e3 (σ : E →+* ℂ) : ‖σ 3‖ = 3 := by
      rw [map_ofNat,← Nat.cast_ofNat (n:=3),Complex.norm_natCast]; norm_num
    simp [h,e3] at e
    linarith [Real.log_pos (show (1:ℝ) < 3 by norm_num)]
  let s := S.toFinset
  let P := s.equivFin.symm.toEmbedding.trans (Function.Embedding.subtype _)
  refine ⟨s.card,Finset.card_pos.mpr ?_,P,?_⟩
  · obtain ⟨v,hv⟩ := T
    exact ⟨v,S.mem_toFinset.mpr hv⟩
  intro v hv
  by_contra bad
  let z : s := ⟨v,S.mem_toFinset.mpr bad⟩
  exact hv ⟨s.equivFin z,by simp [P,z]⟩

variable [Algebra.IsQuadraticExtension ℚ K]

lemma null_flag {v : FinPlace E} (h : q.ordinaryAt v) (f : Fibre K p)
    (he : f.p = v.resPrime.val) (hv : v.abv (q.r^2) = ‖f.σ f.z‖)
    (A : Fin 2 → 𝓞 E) (m : Matches f v A) :
    ∃ F : Flag, F.Null ∧ F.Fits v (fun i => (A i:E)) := by
  have ht : f.p ≠ 3 := by
    intro e
    have l := v.abv_resPrime_lt_one
    rw [← he,e] at l
    norm_num [h.2.1] at l
  have hr : f.ram = false := by
    by_contra! e
    have d := ramified_divides f (by simpa using e)
    rw [he] at d
    have a := (v.abv_lt_one_iff _).mpr ((v.intCast_mem _).mpr d)
    simp [h.2.2] at a
  have hz : f.site.m = 0 := by
    change |f.a| = 0
    simp [Fibre.a,← hv,h.1]
  have c : f.site.c = 0 := by simp [Site.c,hz]
  have d : f.site.d = 0 := by
    rw [Site.d,ite_eq_left hz]
    change penalty f.p f.ram = 0
    simp [penalty,kind,ht,hr,allowance]
  obtain ⟨s⟩ := f.site.exists_choice
  have hw : (f.site.row s).validWeight 0 := by
    simp [Row.validWeight,Row.B,Row.C,Site.row,hz,c]
  let F := f.site.flag s 0 hw
  refine ⟨F,?_,?_⟩
  · exact ⟨zero_mul _,by change f.site.c * _ = _; rw [c,zero_mul],
      by change f.site.d * _ = _; rw [d,zero_mul]⟩
  apply fits_of_embedding
  change (imageRow v A).fits F
  obtain ⟨u,hu,e⟩ := m
  rw [e]
  exact f.fits s hw u hu

end QuadraticFermat.Arithmetic.CoverPoint
