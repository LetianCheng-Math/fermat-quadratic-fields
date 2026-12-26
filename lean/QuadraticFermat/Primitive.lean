import QuadraticFermat.Inputs
namespace QuadraticFermat
variable {K : Type*} [Field K] {x y z : K} {a b c : ℤ}

lemma OnLine.swap (h : OnLine a b c x y z) : OnLine b a c y x z := by
  unfold OnLine at *
  rwa [add_comm ((b:K)*y)]

lemma PermutedLine.swap (h : PermutedLine a b c x y z) : PermutedLine b a c x y z := by
  rcases h with h|h|h|h|h|h
  · exact .inr (.inr (.inr (.inl h.swap)))
  · exact .inr (.inr (.inr (.inr (.inr h.swap))))
  · exact .inr (.inr (.inr (.inr (.inl h.swap))))
  · exact .inl h.swap
  · exact .inr (.inr (.inl h.swap))
  · exact .inr (.inl h.swap)

lemma OnLine.cancel [CharZero K] {d : ℤ} (hd : d ≠ 0) (h : OnLine (d*a) (d*b) (d*c) x y z) :
    OnLine a b c x y z := by
  unfold OnLine at *
  apply mul_left_cancel₀ (show (d:K) ≠ 0 by exact_mod_cast hd)
  simp only [Int.cast_mul] at h
  rw [mul_zero]
  linear_combination h

lemma PermutedLine.cancel [CharZero K] {d : ℤ} (hd : d ≠ 0)
    (h : PermutedLine (d*a) (d*b) (d*c) x y z) : PermutedLine a b c x y z := by
  unfold PermutedLine at *
  exact h.imp (OnLine.cancel hd) (fun h => h.imp (OnLine.cancel hd)
    (fun h => h.imp (OnLine.cancel hd) (fun h => h.imp (OnLine.cancel hd)
      (fun h => h.imp (OnLine.cancel hd) (OnLine.cancel hd)))))

variable [CharZero K]

private lemma primitive_pos {k : ℕ} (ha : a ≠ 0) (ab : a.natAbs ≤ b.natAbs)
    (bc : b.natAbs ≤ k) (h : PermutedLine a b k x y z) :
    ∃ i j : ℤ, ∃ m : ℕ, Ordered i j m ∧ PermutedLine i j m x y z ∧ m ≤ k := by
  let g := Nat.gcd (Nat.gcd a.natAbs b.natAbs) k
  have ag : g ∣ Nat.gcd a.natAbs b.natAbs := Nat.gcd_dvd_left _ _
  have ak : g ∣ k := Nat.gcd_dvd_right _ _
  have hk : k ≠ 0 := by omega
  have gp : 0 < g := Nat.pos_of_dvd_of_pos ak (by omega)
  have hg : g = Nat.gcd (Nat.gcd a.natAbs b.natAbs) k := rfl
  obtain ⟨i,hi⟩ := Int.natCast_dvd.mpr (ag.trans (Nat.gcd_dvd_left _ _))
  obtain ⟨j,hj⟩ := Int.natCast_dvd.mpr (ag.trans (Nat.gcd_dvd_right _ _))
  obtain ⟨m,hm⟩ := ak
  rw [hi,hj,hm,Int.natCast_mul] at h
  have h' := h.cancel (by exact_mod_cast gp.ne')
  have ia : 1 ≤ i.natAbs := Int.natAbs_pos.mpr (by intro e; simp [e] at hi; contradiction)
  rw [hi,hj,Int.natAbs_mul,Int.natAbs_mul,Int.natAbs_natCast] at ab
  rw [hj,hm,Int.natAbs_mul,Int.natAbs_natCast] at bc
  have ij := Nat.le_of_mul_le_mul_left ab gp
  have jm := Nat.le_of_mul_le_mul_left bc gp
  have small := (Nat.le_mul_of_pos_left m gp).trans_eq hm.symm
  have prim : (i.natAbs.gcd j.natAbs).gcd m = 1 := by
    apply Nat.mul_left_cancel gp
    rw [Nat.mul_one,← Nat.gcd_mul_left,← Nat.gcd_mul_left]
    conv_rhs => rw [hg]
    rw [hi,hj,hm,Int.natAbs_mul,Int.natAbs_mul,Int.natAbs_natCast]
  by_cases tie : i = (m:ℤ) ∧ j ≠ i
  · refine ⟨j,i,m,⟨by omega,by omega,by omega,by rwa [Nat.gcd_comm j.natAbs],?_⟩,h'.swap,small⟩
    omega
  exact ⟨i,j,m,⟨ia,ij,jm,prim,by tauto⟩,h',small⟩

private lemma primitive_sorted (ha : a ≠ 0) (ab : a.natAbs ≤ b.natAbs)
    (bc : b.natAbs ≤ c.natAbs) (h : PermutedLine a b c x y z) :
    ∃ i j : ℤ, ∃ m : ℕ, Ordered i j m ∧ PermutedLine i j m x y z ∧ m ≤ c.natAbs := by
  rcases le_total 0 c with hp|hn
  · apply primitive_pos ha ab bc
    rwa [Int.natCast_natAbs,abs_of_nonneg hp]
  have h' : PermutedLine (-1 * -a) (-1 * -b) (-1 * (c.natAbs:ℤ)) x y z := by
    rwa [Int.natCast_natAbs,abs_of_nonpos hn,neg_one_mul,neg_one_mul,neg_one_mul,
      neg_neg,neg_neg,neg_neg]
  exact primitive_pos (neg_ne_zero.mpr ha) (by simpa using ab)
    (by simpa using bc) (h'.cancel (by decide))

/-- Sort the coefficients, remove their common divisor and handle the tie
that the signed search omits. Any common upper bound is preserved. -/
theorem primitive_line {L : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (al : a.natAbs ≤ L) (bl : b.natAbs ≤ L) (cl : c.natAbs ≤ L)
    (h : OnLine a b c x y z) :
    ∃ i j : ℤ, ∃ m : ℕ, Ordered i j m ∧ PermutedLine i j m x y z ∧ m ≤ L := by
  have aux {u v w : ℤ} (hu : u ≠ 0) (hv : v ≠ 0) (a1 : u.natAbs ≤ w.natAbs)
      (a2 : v.natAbs ≤ w.natAbs) (wl : w.natAbs ≤ L) (e : PermutedLine u v w x y z) :
      ∃ i j : ℤ, ∃ m : ℕ, Ordered i j m ∧ PermutedLine i j m x y z ∧ m ≤ L := by
    rcases le_total u.natAbs v.natAbs with l|l
    · obtain ⟨i,j,m,o,t,b⟩ := primitive_sorted hu l a2 e
      exact ⟨i,j,m,o,t,b.trans wl⟩
    · obtain ⟨i,j,m,o,t,b⟩ := primitive_sorted hv l a1 e.swap
      exact ⟨i,j,m,o,t,b.trans wl⟩
  by_cases e : a.natAbs ≤ c.natAbs ∧ b.natAbs ≤ c.natAbs
  · exact aux ha hb e.1 e.2 cl (.inl h)
  unfold OnLine at h
  by_cases f : b.natAbs ≤ a.natAbs ∧ c.natAbs ≤ a.natAbs
  · exact aux hb hc f.1 f.2 al (.inr (.inl (by unfold OnLine; linear_combination h)))
  exact aux hc ha (by omega) (by omega) bl
    (.inr (.inr (.inl (by unfold OnLine; linear_combination h))))
end QuadraticFermat
