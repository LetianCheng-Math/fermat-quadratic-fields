import QuadraticFermat.LocalInput
import QuadraticFermat.Frobenius
noncomputable section
open OAI.NumberTheory.Beal
namespace QuadraticFermat.Local
variable {p : ℕ} [Fact p.Prime] {x y : PadicAlgCl p} {a b d e : ℝ}

def std : Basis := ⟨-1,0,0,-1,by decide⟩

lemma std_fit {w U : PadicAlgCl p} (h1 : 1-U ≠ 0) (h : JBound (ratio w U) 0 d) :
    std.Fits (1-U) (w-w^2*U) 0 d := by
  have generic (s t : PadicAlgCl p) (hs : s ≠ 0) (ht : JBound (t/s) 0 d) :
      std.Fits s t 0 d := by
    simpa [Basis.Fits,Basis.den,Basis.num,std,hs] using ht
  exact generic _ _ h1 h

lemma positive_swap {r w U : PadicAlgCl p} {m b : ℝ} (hw : w^2+w+1=0)
    (hb : 1 ≤ b) (hm : 17/2 ≤ m)
    (jr : JExact (r^2) 0 (0-b)) (jt : JExact (1-r^2) m (m-b))
    (eq : U^3=(1+r)/(1-r)) :
    let u := (m-2*v₂ p)/3
    let d := min 0 (u-(b+v₂ p)-v₃ p)
    std.Fits (1-U) (w-w^2*U) 0 (min (-(v₃ p/2)) (v₃ p/2+d)) := by
  have hp : v₂ p ≤ 1 := by unfold v₂; split <;> norm_num
  obtain ⟨t,ht,h1,h2⟩ := factor_order jt.val (by linarith)
  rcases ht with rfl|rfl
  · have he : U^3=(1-t^2)/(1-t)^2 := by rw [eq]; field_simp [h1.ne]; ring
    obtain ⟨v,h⟩ := inactive_positive hw hb hm jr jt h1 he
    exact std_fit v.ne h
  · rw [sub_neg_eq_add] at h1
    rw [← sub_eq_add_neg] at h2
    have hu : U ≠ 0 := fun h => (div_ne_zero h1.ne h2.ne) (by simpa [h] using eq.symm)
    have he : (U⁻¹)^3=(1-(-r)^2)/(1-(-r))^2 := by
      rw [inv_pow,eq,inv_div,sub_neg_eq_add,neg_sq]
      field_simp [h1.ne]; ring
    have hw' : (w^2)^2+w^2+1=0 := by linear_combination (w^2-w+1)*hw
    obtain ⟨v,h⟩ := inactive_positive hw' hb hm
      (r:= -r) (V:=U⁻¹) (by rwa [neg_sq]) (by rwa [neg_sq]) (by rwa [sub_neg_eq_add]) he
    have hs := (std_fit v.ne h).scale (neg_ne_zero.mpr hu)
    have w4 : (w^2)^2=w := by linear_combination w*(w-1)*hw
    rw [w4, show -U*(1-U⁻¹)=1-U by field_simp; ring,
      show -U*(w^2-w*U⁻¹)=w-w^2*U by field_simp; ring] at hs
    exact hs

variable {K : Type*} [Field K] [Algebra ℚ K] [Algebra.IsQuadraticExtension ℚ K]
variable {σ : K →+* PadicAlgCl p} {ram : Bool}

theorem positive_input {r w U : PadicAlgCl p} {m : ℝ}
    (E : Environment σ ram) (hw : w^2+w+1=0) (hm : threshold (kind p ram) ≤ m)
    (z : K) (he : r^2 = σ z) (hr : VExact p (σ z) 0) (ht : VExact p (1-r^2) m)
    (eq : U^3=(1+r)/(1-r)) :
    std.Fits (1-U) (w-w^2*U) 0 (penalty p ram) := by
  have hm' := (minVal p ram).trans hm
  have j := base_element E z hr le_rfl
  have k := base_element E (1-z) (a:=m) (by rwa [map_sub,map_one,← he]) (by linarith)
  rw [← he] at j
  rw [map_sub,map_one,← he] at k
  have hb : 1 ≤ baseLoss p ram := by unfold baseLoss; split <;> linarith [v₂nn p]
  exact (positive_swap hw hb hm' j k eq).weaken le_rfl (cost_positive p ram hm)

theorem units_input {r w U : PadicAlgCl p} (E : Environment σ ram)
    (hw : w^2+w+1=0) (z : K) (he : r^2 = σ z) (hr : VExact p (σ z) 0)
    (h1 : VExact p (1-r) 0) (h2 : VExact p (1+r) 0)
    (eq : U^3=(1+r)/(1-r)) :
    std.Fits (1-U) (w-w^2*U) 0 (penalty p ram) ∨
      (Basis.flag 0).Fits (1-U) (w-w^2*U) 0 (penalty p ram) := by
  by_cases hp : p=2
  · subst p
    have complement : VExact 2 (1-σ z) 0 := by
      rw [← he, show 1-r^2=(1-r)*(1+r) by ring]
      simpa using h1.mul h2
    have h := two_unit_base σ z hr complement
    rw [← he] at h
    have g := two_units hw (unit_cube le_rfl h h1 h2 eq).1
    have pl : penalty 2 ram ≤ 0 := by cases ram <;> norm_num [penalty,kind,allowance]
    rcases g with ⟨hx,hy⟩|⟨hx,hy⟩
    · exact .inl ((std_fit hx hy).weaken le_rfl pl)
    · right
      change (Basis.base false).Fits _ _ _ _
      have generic (s t : PadicAlgCl 2) (ht : t ≠ 0) (hs : JBound (-(s/t)) 0 0) :
          (Basis.base false).Fits s t 0 0 := by
        simpa [Basis.base,Basis.Fits,Basis.den,Basis.num,neg_div,ht] using hs
      exact (generic _ _ hx hy).weaken le_rfl pl
  · left
    have lo : 0 ≤ step ram := by unfold step; split <;> norm_num
    have hi : step ram ≤ 1 := by unfold step; split <;> norm_num
    have h := (odd_integral σ hp E.residue lo hi z hr.bound).exact hr
    rw [← he] at h
    obtain ⟨cube,hv⟩ := unit_cube (by linarith : step ram-1≤0) h h1 h2 eq
    have bounds := cost_units ram hp
    exact std_fit (hv hp).ne (inactive_odd hw (by linarith) cube (hv hp) bounds.1 bounds.2)

end QuadraticFermat.Local
