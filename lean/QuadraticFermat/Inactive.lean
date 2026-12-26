import QuadraticFermat.Active
noncomputable section
open OAI.NumberTheory.Beal
namespace QuadraticFermat.Local
variable {p : ℕ} [Fact p.Prime] {x y : PadicAlgCl p} {a b d e : ℝ}

/-- Work with the expression ω² + ρ/(1-V). This retains the valuation
of ρ in the coefficient of the derivative of V. -/
def ratio (w V : PadicAlgCl p) := (w-w^2*V)/(1-V)

lemma ratio_bound {w V : PadicAlgCl p} (hw : w^2+w+1=0) (hv : JBound V 0 d)
    (hd : d ≤ 0) (hu : VExact p (1-V) 0)
    (h1 : e ≤ -(v₃ p/2)) (h2 : e ≤ v₃ p/2+d) :
    JBound (ratio w V) 0 e := by
  obtain ⟨_,hω,hρ,_⟩ := root_data hw
  have h := ((JExact.one.bound.mono le_rfl hd).sub hv).exact hu
  rw [show ratio w V = w^2+(w-w^2)/(1-V) by unfold ratio; field_simp [hu.ne]; ring]
  exact (hω.bound.mono le_rfl h1).add
    ((hρ.bound.div h).mono (by linarith [v₃nn p]) (le_min (by linarith) (by linarith)))

lemma square_gain (h : JExact x a (a-b)) (hb : v₂ p ≤ b) :
    JExact (x^2) (2*a) (2*a-b+v₂ p) := by
  refine ⟨by simpa using h.val.pow 2,fun j => ?_⟩
  have proxy := (j.proxy h.val.bound).pow 2
  rw [proxy.der_iff (by push_cast; linarith : 2*a-b+v₂ p ≤ _)]
  have g := ((two (p:=p)).coe.mul h.val.coe).bound.mul (h.der j)
  simp only [PadicComplex.coe_eq,map_ofNat] at g
  norm_num
  exact g.mono (by linarith)

/-- The two factors 1+r and 1-r. Their sum and product determine which
valuation is small even when the prime is 2. -/
lemma factor_order {r : PadicAlgCl p} {m : ℝ}
    (h : VExact p (1-r^2) m) (hm : 2*v₂ p < m) :
    ∃ t, (t=r ∨ t= -r) ∧ VExact p (1-t) (v₂ p) ∧ VExact p (1+t) (m-v₂ p) := by
  rw [show 1-r^2=(1-r)*(1+r) by ring] at h
  obtain ⟨hl,hr⟩ := mul_ne_zero_iff.mp h.ne
  obtain ⟨l,L⟩ := VExact.exists (p:=p) hl
  obtain ⟨k,R⟩ := VExact.exists (p:=p) hr
  have e := (L.mul R).unique h
  have ht : VExact p (1-r+(1+r)) (v₂ p) := by rw [show 1-r+(1+r)=2 by ring]; exact two
  have he : l ≠ k := by
    intro eq
    have := ht.bound_iff.mp (L.bound.add (eq.symm ▸ R.bound))
    linarith
  have hc := (L.add_of_ne R he).unique ht
  rcases le_total l k with lt|lt
  · rw [min_eq_left lt] at hc
    exact ⟨r,.inl rfl,hc ▸ L,by rwa [show m-v₂ p=k by linarith]⟩
  · rw [min_eq_right lt] at hc
    exact ⟨-r,.inr rfl,by rwa [sub_neg_eq_add,← hc],
      by rwa [← sub_eq_add_neg,show m-v₂ p=l by linarith]⟩

/-- Positive m_A. The square in the denominator restores one unit of
precision at 2. The cube root costs one unit at 3. -/
theorem inactive_positive {r w V : PadicAlgCl p} {m b : ℝ}
    (hw : w^2+w+1=0) (hb : 1 ≤ b) (hm : 17/2 ≤ m)
    (jr : JExact (r^2) 0 (0-b))
    (jt : JExact (1-r^2) m (m-b))
    (small : VExact p (1-r) (v₂ p))
    (eq : V^3=(1-r^2)/(1-r)^2) :
    let u := (m-2*v₂ p)/3
    let d := min 0 (u-(b+v₂ p)-v₃ p)
    VExact p (1-V) 0 ∧ JBound (ratio w V) 0 (min (-(v₃ p/2)) (v₃ p/2+d)) := by
  have hn := v₂nn p
  have ht : v₂ p ≤ 1 := by unfold v₂; split <;> norm_num
  have j := jr.of_pow (by simpa using two (p:=p) : VExact p ((2:ℕ):PadicAlgCl p) (v₂ p))
  push_cast at j
  have den : JExact (1-r) (v₂ p) (v₂ p-(b+2*v₂ p)) := by
    exact ((JExact.one.bound.sub_min j.bound).exact small).mono (le_min (by linarith) (by linarith))
  have sq := square_gain den (by linarith)
  rw [show 2*v₂ p-(b+2*v₂ p)+v₂ p = 2*v₂ p-(b+v₂ p) by ring] at sq
  have hj := (jt.mono (by linarith : m-(b+v₂ p) ≤ _)).div_loss sq
  rw [← eq] at hj
  have hv := hj.of_pow (by simpa using three (p:=p) : VExact p ((3:ℕ):PadicAlgCl p) (v₃ p))
  push_cast at hv
  have pos : 0 < (m-2*v₂ p)/3 := by linarith
  have hv1 := VExact.one.sub_of_lt hv.val.bound pos
  exact ⟨hv1,ratio_bound hw (hv.bound.mono pos.le (min_le_right 0 _)) (min_le_left ..)
    hv1 (min_le_left ..) (min_le_right ..)⟩

/-- Unit branch at odd primes. At 3, characteristic 3 makes the
derivative of the cube divisible by 3, while the numerator recovers 1/2. -/
theorem inactive_odd {w U : PadicAlgCl p} (hw : w^2+w+1=0) (hd : d ≤ 0)
    (cube : JExact (U^3) 0 d) (unit : VExact p (1-U) 0)
    (h1 : e ≤ -(v₃ p/2)) (h2 : e ≤ d-v₃ p/2) :
    JBound (ratio w U) 0 e := by
  have hc : JExact (U^3) 0 (0-(-d)) := cube.mono (by linarith)
  have h := hc.of_pow (by simpa using three (p:=p) : VExact p ((3:ℕ):PadicAlgCl p) (v₃ p))
  push_cast at h
  rw [zero_div] at h
  exact ratio_bound hw h.bound (by linarith [v₃nn p]) unit h1 (by linarith)


lemma exact_unit_of_product {x y : PadicAlgCl p} (hx : VBound p x 0)
    (hy : VBound p y 0) (he : VExact p (x*y) 0) : VExact p x 0 := by
  obtain ⟨c,hc⟩ := VExact.exists (p:=p) (mul_ne_zero_iff.mp he.ne).1
  have lo := hc.bound_iff.mp hx
  have hi := he.bound_iff.mp (hc.bound.mul hy)
  rwa [show (0:ℝ) = c by linarith]

lemma one_unit {x y : PadicAlgCl p} (hx : VBound p x 0) (_hy : VBound p y 0)
    (h : VExact p (x-y) 0) : VExact p x 0 ∨ VExact p y 0 := by
  by_cases he : x = 0
  · right
    rw [he,zero_sub] at h
    simpa using h.neg
  obtain ⟨c,hc⟩ := VExact.exists (p:=p) he
  rcases (hc.bound_iff.mp hx).eq_or_lt with h0|h0
  · exact .inl (by rwa [h0])
  right
  have := h.sub_of_lt hc.bound h0
  rw [sub_right_comm,sub_self,zero_sub] at this
  simpa using this.neg

theorem unit_cube {r U : PadicAlgCl p} (hd : d ≤ 0)
    (jr : JExact (r^2) 0 d) (h1 : VExact p (1-r) 0) (h2 : VExact p (1+r) 0)
    (eq : U^3=(1+r)/(1-r)) :
    JExact (U^3) 0 d ∧ (p ≠ 2 → VExact p (1-U) 0) := by
  have j := (jr.mono (by linarith : 0-(-d) ≤ d)).of_pow
    (by simpa using two (p:=p) : VExact p ((2:ℕ):PadicAlgCl p) (v₂ p))
  rw [zero_div] at j
  have den := (JExact.one.bound.sub_min j.bound).exact h1
  have hj := two_jet.div den
  have hu : VExact p (U^3) 0 := by rw [eq]; simpa using h2.div h1
  have eq' : U^3 = 2/(1-r)-1 := by rw [eq]; field_simp [h1.ne]; ring
  constructor
  · refine (show JBound (U^3) 0 d from ?_).exact hu
    rw [eq']
    apply (hj.bound.sub_min JExact.one.bound).mono (le_min (by linarith [v₂nn p]) le_rfl)
    apply le_min _ hd
    rw [min_def]
    split
    · rw [min_def]; split <;> linarith [v₂nn p]
    · linarith
  intro hp
  have hu0 : VBound p U 0 := by simpa using (hu.of_pow (by decide)).bound
  have h2' : VExact p (2:PadicAlgCl p) 0 := by simpa [v₂,hp] using (two (p:=p))
  have g : VExact p (1-U^3) 0 := by
    rw [eq,show 1-(1+r)/(1-r) = -(2*r/(1-r)) by field_simp [h1.ne]; ring]
    simpa using ((h2'.mul j.val).div h1).neg
  have hf : VBound p (1+U+U*U) 0 := (VExact.one.bound.add hu0).add
    ((hu0.mul hu0).mono (by norm_num))
  exact exact_unit_of_product (VExact.one.bound.sub hu0) hf
    (by rw [show (1-U)*(1+U+U*U)=1-U^3 by ring]; exact g)

/-- A signed coordinate basis covers both possible pivots at the prime 2. -/
theorem two_units {w U : PadicAlgCl 2} (hw : w^2+w+1=0) (cube : JExact (U^3) 0 0) :
    let s := 1-U
    let t := w-w^2*U
    (s ≠ 0 ∧ JBound (t/s) 0 0) ∨ (t ≠ 0 ∧ JBound (-(s/t)) 0 0) := by
  have v : v₃ 2 = 0 := by norm_num [v₃]
  have h := (cube.mono (by norm_num : (0:ℝ)-0 ≤ 0)).of_pow
    (by simpa using three (p:=2) : VExact 2 ((3:ℕ):PadicAlgCl 2) (v₃ 2))
  obtain ⟨jw,jw2,jrho,_⟩ := root_data hw
  simp only [v,zero_div,neg_zero,sub_zero] at h jw jw2 jrho
  have js := JExact.one.bound.sub h.bound
  have jt := jw.bound.sub ((jw2.mul h).bound.mono (by norm_num) (by norm_num))
  have hh : VExact 2 ((w-w^2*U)-w^2*(1-U)) 0 := by
    rw [show (w-w^2*U)-w^2*(1-U) = w-w^2 by ring]; exact jrho.val
  rcases one_unit jt.val ((jw2.val.bound.mul js.val).mono (by norm_num)) hh with ht|hs
  · exact .inr ⟨ht.ne,(js.div (jt.exact ht)).neg.mono (by norm_num) (by norm_num)⟩
  · have s0 : VExact 2 (1-U) 0 := by
      simpa [mul_div_cancel_left₀ _ jw2.val.ne] using hs.div jw2.val
    exact .inl ⟨s0.ne,(jt.div (js.exact s0)).mono (by norm_num) (by norm_num)⟩

end QuadraticFermat.Local
