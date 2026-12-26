import QuadraticFermat.QuadraticJet
noncomputable section
open OAI.NumberTheory.Beal
namespace QuadraticFermat.Local
variable {p : ℕ} [Fact p.Prime] {x y : PadicAlgCl p} {a b d e : ℝ}

lemma three_jet : JExact (3:PadicAlgCl p) (v₃ p) 0 :=
  (by simpa using JBound.natCast (p:=p) 3 : JBound (3:PadicAlgCl p) 0 0).exact three

lemma two_jet : JExact (2:PadicAlgCl p) (v₂ p) 0 :=
  (by simpa using JBound.natCast (p:=p) 2 : JBound (2:PadicAlgCl p) 0 0).exact two

theorem root_data {w : PadicAlgCl p} (hw : w^2+w+1=0) :
    JExact w 0 (-(v₃ p/2)) ∧ JExact (w^2) 0 (-(v₃ p/2)) ∧
    JExact (w-w^2) (v₃ p/2) (-(v₃ p/2)) ∧ VExact p (1-w) (v₃ p/2) ∧
    VExact p (1-w^2) (v₃ p/2) := by
  have cube : w^3=1 := by linear_combination (w-1)*hw
  have unit : VExact p w 0 := by
    have h : VExact p (w^3) 0 := cube.symm ▸ VExact.one
    simpa using h.of_pow (by decide)
  have hh : VExact p (w-w^2) (v₃ p/2) := by
    have he : (w-w^2)^2 = -3 := by linear_combination hw + (w-2)*cube
    have h : VExact p ((w-w^2)^2) (v₃ p) := by rw [he]; exact three.neg
    simpa using h.of_pow (by decide)
  have dj : VExact p (2*w - (-1)) (v₃ p/2) := by
    rw [show 2*w - (-1) = w-w^2 by linear_combination hw]
    exact hh
  have h := quadratic_step (a:=0) (t:=0) (l:=0) unit.bound
    (JExact.one.neg.bound.mono le_rfl (by norm_num))
    (JExact.one.bound.mono (by norm_num) (by norm_num))
    (by linear_combination hw) dj le_rfl le_rfl
  have jw : JExact w 0 (-(v₃ p/2)) := (h.exact unit).mono (by linarith)
  have jw' : JExact (w^2) 0 (-(v₃ p/2)) := by
    rw [sq]
    exact jet_weaken (jw.mul jw) (by norm_num) (le_min (by linarith) (by linarith))
  have one : VExact p (1-w) (v₃ p/2) := by
    have h1 := hh.div unit
    rw [show (w-w^2)/w = 1-w by field_simp [unit.ne],sub_zero] at h1
    exact h1
  have other := one.mul jw'.val
  rw [show (1-w)*w^2 = -(1-w^2) by linear_combination -cube,add_zero] at other
  exact ⟨jw,jw', (jw.bound.sub jw'.bound).exact hh,one,by simpa using other.neg⟩

/-- In the active branch, divide the difference of cubes by its two unit
or near-unit factors, kept together so that their jet errors cancel. -/
theorem close_branch {Z W : PadicAlgCl p} {m L : ℝ}
    (hm : 17/2 ≤ m) (hL : 1 ≤ L) (hu : L ≤ 3)
    (hz : JExact Z (m/2) (m/2-L))
    (eq : W^3=(1+Z)/(1-Z)) (near : VBound p (W-1) 2) :
    JExact (W-1) (m/2+v₂ p-v₃ p) (m/2+v₂ p-v₃ p-L) := by
  have hn := v₃nn p
  have hn' : v₃ p ≤ 1 := by unfold v₃; split <;> norm_num
  have h2 := v₂nn p
  have h2' : v₂ p ≤ 1 := by unfold v₂; split <;> norm_num
  have pl : JExact (1+Z) 0 0 :=
    (JExact.one.add_of_lt hz.bound (by linarith)).mono (le_min le_rfl (by linarith))
  have mi : JExact (1-Z) 0 0 :=
    (JExact.one.sub_of_lt hz.bound (by linarith)).mono (le_min le_rfl (by linarith))
  have cube : JExact (W^3) 0 (0-0) := by
    rw [eq]; exact jet_weaken (pl.div mi) (by norm_num) (by norm_num)
  have root : JExact W 0 (-(v₃ p)) := by
    have h := cube.of_pow (by simpa using three (p:=p) :
      VExact p ((3:ℕ):PadicAlgCl p) (v₃ p))
    simpa using h
  have h : JBound (W-1) 2 (-(v₃ p)) :=
    (root.bound.sub (JExact.one.bound.mono le_rfl (by linarith))).tighten near
  let Q := 3+(3*(W-1)+(W-1)*(W-1))
  have v : JBound (3*(W-1)+(W-1)*(W-1)) 2 0 := by
    exact ((three_jet.bound.mul h).mono (by linarith) (le_min (by linarith) (by linarith))).add
      ((h.mul h).mono (by norm_num) (le_min (by linarith) (by linarith)))
  have jQ : JExact Q (v₃ p) 0 := by
    exact (three_jet.add_of_lt v (by linarith)).mono (by norm_num)
  have js := (two_jet.mul hz).div mi
  have he : W-1 = (2*Z/(1-Z))/Q := by
    apply (eq_div_iff jQ.val.ne).mpr
    calc
      _ = W^3 - 1 := by unfold Q; ring
      _ = _ := by rw [eq]; field_simp [mi.val.ne]; ring
  rw [he]
  apply jet_weaken (js.div jQ) (by ring)
  rw [min_def]
  split
  · linarith
  · rw [min_def]; split
    · linarith
    · rw [min_def]; split <;> linarith


lemma separated {w : PadicAlgCl p} (hw : w^2+w+1=0)
    (hx : VExact p (x-1) a) (hy : VExact p (w*x-1) b) :
    a ≤ 1/2 ∨ b ≤ 1/2 := by
  obtain ⟨u,_,_,v,_⟩ := root_data hw
  have h := (u.val.bound.mul hx.bound).sub_min hy.bound
  rw [show w*(x-1)-(w*x-1) = 1-w by ring,zero_add] at h
  have L := v.bound_iff.mp h
  have hp : v₃ p ≤ 1 := by unfold v₃; split <;> norm_num
  exact min_le_iff.mp (L.trans (by linarith))

/-- Selection of the branch by separation, including residue characteristic 3.
No extension of the jet to a completion or analytic Hensel argument occurs. -/
theorem select_branch {U w Z : PadicAlgCl p} {m : ℝ} (hw : w^2+w+1=0)
    (hz : VExact p Z (m/2)) (hm : 17/2 ≤ m)
    (eq : U^3=(1+Z)/(1-Z)) :
    ∃ W, (W=U ∨ W=w*U ∨ W=w^2*U) ∧ W^3=(1+Z)/(1-Z) ∧ VBound p (W-1) 2 := by
  have w3 : w^3 = 1 := by linear_combination (w-1)*hw
  have m1 : VExact p (1-Z) 0 := VExact.one.sub_of_lt hz.bound (by linarith)
  have prod : (U-1)*(w*U-1)*(w^2*U-1) = 2*Z/(1-Z) := by
    calc
      _ = U^3-1 := by linear_combination (U-1)*(U^2*w3-U*hw)
      _ = _ := by rw [eq]; field_simp [m1.ne]; ring
  have ep := (two.mul hz).div m1
  rw [← prod] at ep
  obtain ⟨hn,hc⟩ := mul_ne_zero_iff.mp ep.ne
  obtain ⟨ha,hb⟩ := mul_ne_zero_iff.mp hn
  obtain ⟨a,ea⟩ := VExact.exists (p:=p) ha
  obtain ⟨b,eb⟩ := VExact.exists (p:=p) hb
  obtain ⟨c,ec⟩ := VExact.exists (p:=p) hc
  have hab := separated hw ea eb
  have hbc := separated hw eb (b:=c) (by rw [← mul_assoc,← sq]; exact ec)
  have hca := separated hw ec (b:=a) (by
    rw [← mul_assoc,show w*w^2=1 by rw [mul_comm,← pow_succ,w3],one_mul]; exact ea)
  have e := ep.unique ((ea.mul eb).mul ec)
  have he := v₂nn p
  by_cases A : 2 ≤ a
  · exact ⟨U,.inl rfl,eq,ea.bound.mono A⟩
  by_cases B : 2 ≤ b
  · exact ⟨w*U,.inr (.inl rfl),by rw [mul_pow,w3,one_mul,eq],eb.bound.mono B⟩
  have C : 2 ≤ c := by
    rcases hab with H|H <;> rcases hbc with I|I <;> rcases hca with J|J <;> linarith
  exact ⟨w^2*U,.inr (.inr rfl),by
    rw [mul_pow,← pow_mul,mul_comm 2 3,pow_mul,w3,one_pow,one_mul,eq],ec.bound.mono C⟩

end QuadraticFermat.Local
