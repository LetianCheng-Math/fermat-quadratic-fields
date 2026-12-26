import QuadraticFermat.QuadraticJet
noncomputable section
open OAI.NumberTheory.Beal
namespace QuadraticFermat.Local
variable {p : ℕ} [Fact p.Prime] {x y : PadicAlgCl p} {a b d e : ℝ}

/-- A single Frobenius step has unit derivative. The input precision may
be negative. We never assume that a jet is continuous. -/
lemma frobenius_step {q : ℕ} (hq : VBound p (q : PadicAlgCl p) 1)
    (hx : VBound p x 0) (h : JBound (x^q-x) 0 d) (hd : d ≤ 0) :
    JBound x 0 d := by
  refine ⟨hx, fun j => ?_⟩
  have u := j.proxy hx
  have v := u.pow q
  rw [mul_zero] at v
  have step := ((v.sub u).der_iff hd).mp (h.der j)
  have hc := hq.coe.mul (hx.coe.pow (q-1))
  rw [mul_zero,add_zero,PadicComplex.coe_eq,map_natCast] at hc
  have he := (VExact.one (p:=p) (K:=ℂ_[p])).sub_of_lt hc (by norm_num)
  apply he.cancel_left
  rw [zero_add]
  apply step.neg.congr
  simp only [PadicComplex.coe_eq]
  ring

variable {K : Type*} [Field K] [Algebra ℚ K] [Algebra.IsQuadraticExtension ℚ K]
variable (σ : K →+* PadicAlgCl p)

/-- Precisely the residue input needed below. For a base of degree two
the residue field has size p or p². In uniformizer units the bound is one. -/
def Residue (σ : K →+* PadicAlgCl p) (r : ℝ) : Prop :=
  ∀ z : K, VBound p (σ z) 0 → VBound p ((σ z)^(p^2) - σ z) r

lemma embedded_bound (z : K) (hz : VBound p (σ z) a) :
    JBound (σ z) a (a-(1+v₂ p)) := by
  by_cases h : σ z = 0
  · rw [h]; exact JBound.zero
  obtain ⟨t,ht⟩ := VExact.exists (p:=p) h
  have low := ht.bound_iff.mp hz
  exact (embedded σ z ht).bound.mono low (by linarith)

lemma frob_p2 : VBound p ((↑(p^2 : ℕ)) : PadicAlgCl p) 1 := by
  rw [Nat.cast_pow]
  exact ((VExact.self (p:=p)).pow 2).bound.mono (by norm_num)

/-- At odd primes the residual congruence recovers the unramified
and tame quadratic bounds with one Frobenius step. -/
theorem odd_integral (hp : p ≠ 2) (hr : Residue σ b) (hb : 0 ≤ b) (hb' : b ≤ 1)
    (z : K) (hz : VBound p (σ z) 0) : JBound (σ z) 0 (b-1) := by
  have h := hr z hz
  have f := embedded_bound σ (z^(p^2)-z) (a:=b) (by simpa using h)
  rw [map_sub,map_pow,show v₂ p = 0 by simp [v₂,hp]] at f
  exact frobenius_step frob_p2 hz (f.mono hb (by linarith)) (by linarith)

omit [Algebra ℚ K] [Algebra.IsQuadraticExtension ℚ K] in
lemma unramified_improve (hr : Residue σ 1) (hd : d ≤ 0)
    (prev : ∀ z, VBound p (σ z) 0 → JBound (σ z) 0 (d-1)) :
    ∀ z, VBound p (σ z) 0 → JBound (σ z) 0 d := by
  intro z hz
  let t := (z^(p^2)-z)/(p:K)
  have h1 := hr z hz
  have he : σ t = ((σ z)^(p^2)-σ z)/(p:PadicAlgCl p) := by simp [t]
  have ht : VBound p (σ t) 0 := by
    rw [he]
    simpa using h1.div VExact.self
  have eq : (p:PadicAlgCl p)*σ t = (σ z)^(p^2)-σ z := by
    rw [he]
    field_simp [VExact.self.ne (p:=p)]
  have h := (JExact.self (p:=p)).bound.mul (prev t ht)
  rw [eq] at h
  exact frobenius_step frob_p2 hz (h.mono (by norm_num) (le_min (by linarith) (by linarith))) hd

theorem unramified_integral (hr : Residue σ 1) (z : K) (hz : VBound p (σ z) 0) :
    JBound (σ z) 0 0 := by
  apply unramified_improve σ hr le_rfl _ z hz
  apply unramified_improve σ hr (by norm_num)
  intro w hw
  apply (embedded_bound σ w hw).mono le_rfl
  unfold v₂
  split <;> norm_num

/-- Exact valuation of a base element written in prime units. -/
theorem unramified_scaled (hr : Residue σ 1) (z : K) (hz : VExact p (σ z) a)
    (n : ℕ) (hn : a = (n:ℝ)) : JExact (σ z) a (a-1) := by
  subst a
  have s := (JExact.self (p:=p)).pow_loss n
  rw [mul_one] at s
  let u := z/(p:K)^n
  have he : σ u = σ z/(p:PadicAlgCl p)^n := by simp [u]
  have hu : VBound p (σ u) 0 := by rw [he]; simpa using (hz.div s.val).bound
  have f := s.bound.mul (unramified_integral σ hr u hu)
  rw [he, mul_div_cancel₀ _ s.val.ne] at f
  exact (f.exact hz).mono (le_min (by linarith) (by linarith))

end QuadraticFermat.Local
