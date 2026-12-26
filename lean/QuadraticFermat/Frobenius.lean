import QuadraticFermat.Residue
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import Mathlib.RingTheory.Frobenius
open OAI.NumberTheory.Beal IsLocalRing
noncomputable section
namespace QuadraticFermat.Local

variable {p : ℕ} [hp : Fact p.Prime]

private lemma clear (x : PadicAlgCl p) (T N : ℚ) (he : x^2-T*x+N=0) :
    ∃ A B C : ℤ, A ≠ 0 ∧ (A:PadicAlgCl p)*x^2+B*x+C = 0 := by
  refine ⟨(T.den:ℤ)*N.den,-T.num*N.den,(T.den:ℤ)*N.num,?_,?_⟩
  · exact mul_ne_zero (by exact_mod_cast T.den_ne_zero) (by exact_mod_cast N.den_ne_zero)
  · have ht := congrArg (algebraMap ℚ (PadicAlgCl p)) (Rat.den_mul_eq_num T)
    have hn := congrArg (algebraMap ℚ (PadicAlgCl p)) (Rat.den_mul_eq_num N)
    simp only [map_mul,map_natCast,map_intCast] at ht hn
    change (T.den:PadicAlgCl p)*T = T.num at ht
    change (N.den:PadicAlgCl p)*N = N.num at hn
    push_cast
    rw [← ht,← hn]
    linear_combination (T.den:PadicAlgCl p)*N.den*he

private lemma primitive (x : PadicAlgCl p) (A B C : ℤ)
    (ha : A ≠ 0) (he : (A:PadicAlgCl p)*x^2+B*x+C=0) :
    ∃ a b c : ℤ, (¬(p:ℤ) ∣ a ∨ ¬(p:ℤ) ∣ b ∨ ¬(p:ℤ) ∣ c) ∧
      (a:PadicAlgCl p)*x^2+b*x+c=0 := by
  by_cases h : ¬(p:ℤ) ∣ A ∨ ¬(p:ℤ) ∣ B ∨ ¬(p:ℤ) ∣ C
  · exact ⟨A,B,C,h,he⟩
  push Not at h
  obtain ⟨⟨a,hA⟩,⟨b,hB⟩,⟨c,hC⟩⟩ := h
  rw [hA] at ha he
  rw [hB,hC] at he
  have h0 := (mul_ne_zero_iff.mp ha).2
  apply primitive x a b c h0
  apply (mul_eq_zero.mp (show (p:PadicAlgCl p)*((a:PadicAlgCl p)*x^2+b*x+c)=0 by
    push_cast at he; linear_combination he)).resolve_left (by exact_mod_cast hp.out.ne_zero)
termination_by A.natAbs
decreasing_by
  rw [hA,Int.natAbs_mul,Int.natAbs_natCast]
  exact (Nat.lt_mul_iff_one_lt_left (Int.natAbs_pos.mpr h0)).mpr hp.out.one_lt

private lemma quad_frob {F : Type*} [Field F] [CharP F p] (x : F)
    (a b c : ℤ) (hn : ¬(p:ℤ) ∣ a ∨ ¬(p:ℤ) ∣ b ∨ ¬(p:ℤ) ∣ c)
    (hx : (a:F)*x^2+b*x+c=0) : x^(p^2)=x := by
  let f := frobenius F p
  have step (t : F) (h : (a:F)*t^2+b*t+c=0) : (a:F)*(f t)^2+b*f t+c=0 := by
    simpa only [map_add,map_mul,map_pow,map_intCast,map_zero] using congrArg f h
  have hy := step _ hx
  have hz := step _ hy
  rw [sq,pow_mul]
  change f (f x) = x
  by_cases e : f x = x
  · rw [e,e]
  by_contra he
  have g : (a:F)*(f x+x)+b = 0 := (mul_eq_zero.mp (show
    (f x-x)*((a:F)*(f x+x)+b)=0 by linear_combination hy-hx)).resolve_left (sub_ne_zero.mpr e)
  have k : (a:F)*(f (f x)+x)+b = 0 := (mul_eq_zero.mp (show
    (f (f x)-x)*((a:F)*(f (f x)+x)+b)=0 by linear_combination hz-hx)).resolve_left
      (sub_ne_zero.mpr he)
  have ha : (a:F) = 0 := (mul_eq_zero.mp (show (a:F)*(f (f x)-f x)=0 by
    linear_combination k-g)).resolve_right (sub_ne_zero.mpr (fun h => e (f.injective h)))
  have hb : (b:F) = 0 := by simpa [ha] using g
  have hc : (c:F) = 0 := by simpa [ha,hb] using hx
  rw [CharP.intCast_eq_zero_iff F p] at ha hb hc
  tauto

variable {K : Type*} [Field K] [Algebra ℚ K] [Algebra.IsQuadraticExtension ℚ K]

/-- Reduction in the ambient algebraic closure. Every integral element of
the embedded quadratic field reduces to a root of X^(p²)-X. -/
theorem residue_lt (σ : K →+* PadicAlgCl p) (z : K) (hz : VBound p (σ z) 0) :
    ‖(σ z)^(p^2)-σ z‖ < 1 := by
  let v := (PadicAlgCl.valued p).v
  let R := v.valuationSubring
  let F := IsLocalRing.ResidueField R
  have red (x : R) : IsLocalRing.residue R x = 0 ↔ ‖(x : PadicAlgCl p)‖ < 1 := by
    rw [IsLocalRing.residue_eq_zero_iff, Valuation.mem_maximalIdeal_iff _ v]
    rfl
  have : CharP F p := by
    apply (CharP.charP_iff_prime_eq_zero (R:=F) hp.out).mpr
    rw [← map_natCast (IsLocalRing.residue R)]
    apply (red _).mpr
    have hh := (VExact.one (K:=PadicAlgCl p) (p:=p)).norm_lt VExact.self.bound (by norm_num)
    simpa using hh
  have hx : σ z ∈ R := by
    rw [show R = v.valuationSubring from rfl,Valuation.mem_valuationSubring_iff]
    change ‖σ z‖ ≤ 1
    simpa [VBound] using hz
  let u : R := ⟨σ z,hx⟩
  have h := Algebra.IsQuadraticExtension.sq_sub_trace_smul_add_norm_eq_zero ℚ z
  rw [Algebra.smul_def] at h
  obtain ⟨A,B,C,ha,he⟩ := clear (σ z) (Algebra.trace ℚ K z) (Algebra.norm ℚ z)
    (by simpa using congrArg σ h)
  obtain ⟨a,b,c,hn,e⟩ := primitive (σ z) A B C ha he
  have er : (a:R)*u^2+b*u+c=0 := by
    apply Subtype.ext
    simpa [u] using e
  have q := quad_frob (p:=p) (IsLocalRing.residue R u) a b c hn
    (by simpa only [map_add,map_mul,map_pow,map_intCast,map_zero] using
      congrArg (IsLocalRing.residue R) er)
  have hr := (red (u^(p^2)-u)).mp (by rw [map_sub,map_pow,q,sub_self])
  simpa [u] using hr


private lemma cast_value (q : ℚ) {a : ℝ} (h : VExact p (q : PadicAlgCl p) a) :
    ∃ n : ℤ, a=n := by
  have hq : q ≠ 0 := by intro he; exact h.ne (by rw [he,Rat.cast_zero])
  exact ⟨_, h.unique (VExact.ratCast hq)⟩

private lemma gap (n : ℤ) {a : ℝ} (l : 0 < a) (h : a < 1) : a ≠ n := by
  intro e
  have pos : (0:ℝ)<n := by linarith
  have lt : (n:ℝ)<1 := by linarith
  have : 0 < n := by exact_mod_cast pos
  have : n < 1 := by exact_mod_cast lt
  omega

theorem half_step (σ : K →+* PadicAlgCl p) (z : K) {a : ℝ}
    (hz : VExact p (σ z) a) (ha : 0 < a) : 1/2 ≤ a := by
  by_contra! h
  let T := Algebra.trace ℚ K z
  let N := Algebra.norm ℚ z
  have eq : (N : PadicAlgCl p) = T*σ z-(σ z)^2 := by
    have g := Algebra.IsQuadraticExtension.sq_sub_trace_smul_add_norm_eq_zero ℚ z
    rw [Algebra.smul_def] at g
    have g' : (σ z)^2 - T*σ z + N = 0 := by simpa [T,N] using congrArg σ g
    linear_combination g'
  have sq := hz.pow 2
  push_cast at sq
  have no : ¬ VExact p (N : PadicAlgCl p) (2*a) := by
    intro he
    obtain ⟨n,hn⟩ := cast_value N he
    exact gap n (by linarith : 0 < 2*a) (by linarith) hn
  by_cases hT : T = 0
  · apply no
    rw [eq,hT,Rat.cast_zero,zero_mul,zero_sub]; exact sq.neg
  have ht := VExact.ratCast (p:=p) hT
  let n := padicValRat p T
  have ne := gap n ha (by linarith)
  have hj : VExact p (N : PadicAlgCl p) (min ((n:ℝ)+a) (2*a)) := by
    rw [eq]
    exact (ht.mul hz).sub_of_ne sq (by change (n:ℝ)+a ≠ 2*a; intro e; exact ne (by linarith))
  rcases le_total ((n:ℝ)+a) (2*a) with le|le
  · rw [min_eq_left le] at hj
    obtain ⟨k,hk⟩ := cast_value N hj
    exact gap (k-n) ha (by linarith) (by push_cast; linarith)
  · rw [min_eq_right le] at hj
    exact no hj

theorem residue_bound (σ : K →+* PadicAlgCl p) (b : ℝ)
    (step : ∀ z : K, ∀ a : ℝ, VExact p (σ z) a → 0 < a → b ≤ a) : Residue σ b := by
  intro z hz
  have ht := residue_lt σ z hz
  by_cases h0 : (σ z)^(p^2)-σ z=0
  · rw [h0]; exact VBound.zero
  obtain ⟨a,ha⟩ := VExact.exists (p:=p) h0
  apply ha.bound.mono
  apply step (z^(p^2)-z) a (by simpa using ha)
  by_contra! le
  have hle : VBound p (1 : PadicAlgCl p) a := VExact.one.bound.mono le
  unfold VBound at hle
  rw [norm_one,← ha] at hle
  exact ht.not_ge hle


/-- Over the prime 2, a unit whose complement is a unit cannot reduce to
a repeated root of a nonzero quadratic over the prime field. -/
private lemma odd_middle {F : Type*} [Field F] [CharP F 2] {x : F}
    (h0 : x ≠ 0) (h1 : 1-x ≠ 0) (a b c : ℤ)
    (hn : ¬(2:ℤ) ∣ a ∨ ¬(2:ℤ) ∣ b ∨ ¬(2:ℤ) ∣ c)
    (h : (a:F)*x^2 + b*x + c = 0) : (b:F) ≠ 0 := by
  intro hb
  rw [hb,zero_mul,add_zero] at h
  have g : (a:F)*x+c = 0 := by
    apply (frobenius F 2).injective
    rw [map_add,map_mul,map_intCast,map_intCast,frobenius_def,map_zero,h]
  have ha : (a:F)=0 := by
    apply (mul_eq_zero.mp (show (a:F)*(x*(1-x))=0 by linear_combination g-h)).resolve_right
    exact mul_ne_zero h0 h1
  have hc : (c:F)=0 := by simpa [ha] using g
  rw [CharP.intCast_eq_zero_iff F 2] at ha hb hc
  norm_num at ha hb hc
  tauto

private lemma integral_coeff (x : PadicAlgCl 2) (a b c : ℤ)
    (hx : VExact 2 x 0) (hb : VExact 2 (b:PadicAlgCl 2) 0)
    (h : (a:PadicAlgCl 2)*x^2 + b*x + c = 0) : JExact x 0 0 := by
  refine ⟨hx, fun j => ?_⟩
  have coeff (n : ℤ) : j.Proxy (n : PadicAlgCl 2) 0 0 :=
    ⟨(JBound.intCast n).val,by simpa using (JBound.intCast n).der j⟩
  have X := j.proxy hx.bound
  have u := (coeff a).mul (X.pow 2)
  have v := (coeff b).mul X
  simp only [mul_zero,add_zero] at u
  rw [add_zero] at v
  have f := (u.add v).add (coeff c)
  rw [h] at f
  have e := (f.der_iff le_rfl).mp (by rw [j.D_zero]; exact VBound.zero)
  have high : VBound 2 ((a:PadicAlgCl 2)*2*x) 1 := by
    have t := ((JBound.intCast (p:=2) a).val.mul (two (p:=2)).bound).mul hx.bound
    simpa [v₂] using t
  have unit := hb.add_of_lt high (by norm_num)
  apply unit.coe.cancel_left
  rw [add_zero]
  apply e.congr
  simp only [PadicComplex.coe_eq,map_add,map_mul,map_intCast,map_ofNat]
  norm_num
  ring

/-- Direct proof in residue characteristic 2. Neither a ramification
classification nor the degree of the residue field is an input. -/
theorem two_unit_base (σ : K →+* PadicAlgCl 2) (z : K)
    (h0 : VExact 2 (σ z) 0) (h1 : VExact 2 (1-σ z) 0) : JExact (σ z) 0 0 := by
  let v := (PadicAlgCl.valued 2).v
  let R := v.valuationSubring
  let F := IsLocalRing.ResidueField R
  have red (x : R) : IsLocalRing.residue R x = 0 ↔ ‖(x : PadicAlgCl 2)‖ < 1 := by
    rw [IsLocalRing.residue_eq_zero_iff, Valuation.mem_maximalIdeal_iff _ v]
    rfl
  have : CharP F 2 := by
    apply (CharP.charP_iff_prime_eq_zero (R:=F) Nat.prime_two).mpr
    rw [← map_natCast (IsLocalRing.residue R)]
    apply (red _).mpr
    have hh := (VExact.one (K:=PadicAlgCl 2) (p:=2)).norm_lt VExact.self.bound (by norm_num)
    norm_num at hh ⊢
    exact hh
  have h := Algebra.IsQuadraticExtension.sq_sub_trace_smul_add_norm_eq_zero ℚ z
  rw [Algebra.smul_def] at h
  obtain ⟨A,B,C,ha,he⟩ := clear (σ z) (Algebra.trace ℚ K z) (Algebra.norm ℚ z)
    (by simpa using congrArg σ h)
  obtain ⟨a,b,c,hn,e⟩ := primitive (σ z) A B C ha he
  let u : R := ⟨σ z, by
    change ‖σ z‖ ≤ 1
    simpa [VBound] using h0.bound⟩
  have er : (a:R)*u^2+b*u+c=0 := by
    apply Subtype.ext
    simpa [u] using e
  have ex0 : IsLocalRing.residue R u ≠ 0 := by
    rw [ne_eq,red]
    change ¬‖σ z‖ < 1
    simp [show ‖σ z‖ = 1 by simpa [VExact] using h0]
  have ex1 : 1-IsLocalRing.residue R u ≠ 0 := by
    rw [← map_one (IsLocalRing.residue R),← map_sub,ne_eq,red]
    have hx : ‖(1:PadicAlgCl 2)-σ z‖ = 1 := by simpa [VExact] using h1
    simp [u,hx]
  have hb := odd_middle ex0 ex1 a b c (by simpa using hn)
    (by simpa only [map_add,map_mul,map_pow,map_intCast,map_zero] using
      congrArg (IsLocalRing.residue R) er)
  have vl : VExact 2 (b:PadicAlgCl 2) 0 := by
    rw [← map_intCast (IsLocalRing.residue R),ne_eq,red,not_lt] at hb
    have upper := (JBound.intCast (p:=2) b).val
    simp [VExact,VBound] at hb upper ⊢
    exact le_antisymm upper hb
  exact integral_coeff _ a b c h0 vl e

end QuadraticFermat.Local
