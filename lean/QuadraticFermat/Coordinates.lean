import QuadraticFermat.Flags
import QuadraticFermat.Inactive
noncomputable section
open OAI.NumberTheory.Beal
namespace QuadraticFermat.Local
variable {p : ℕ} [Fact p.Prime] {x y : PadicAlgCl p} {a b d e : ℝ}

structure Basis where
  u : ℤ
  v : ℤ
  r : ℤ
  s : ℤ
  det : u*s-v*r=1

namespace Basis

def rot (F : Basis) : Basis :=
  ⟨-F.u-F.v,F.u,-F.r-F.s,F.r,by linear_combination F.det⟩

def cost (F : Basis) := F.u^2 + F.u*F.v + F.v^2

@[simp] lemma rot_cost (F : Basis) : F.rot.cost = F.cost := by
  simp only [cost,rot]; ring

def base (j : Bool) : Basis :=
  if j then ⟨2,-1,1,0,by decide⟩ else ⟨0,1,-1,0,by decide⟩

def flag (i : Fin 6) : Basis :=
  let f := base (decide (3 ≤ i.val))
  if i.val%3=0 then f else if i.val%3=1 then f.rot else f.rot.rot

lemma flag_cost (i : Fin 6) : (flag i).cost = if 3 ≤ i.val then 3 else 1 := by
  revert i
  decide

def num (F : Basis) (x y : PadicAlgCl p) := F.u*y-F.v*x
def den (F : Basis) (x y : PadicAlgCl p) := x*F.s-y*F.r
def Fits (F : Basis) (x y : PadicAlgCl p) (c d : ℝ) :=
  F.den x y ≠ 0 ∧ JBound (F.num x y/F.den x y) c d

lemma Fits.weaken {F : Basis} (h : F.Fits x y a d) (h1 : b ≤ a) (h2 : e ≤ d) :
    F.Fits x y b e := ⟨h.1,h.2.mono h1 h2⟩

lemma Fits.scale {F : Basis} {k : PadicAlgCl p} (h : F.Fits x y a d) (hl : k ≠ 0) :
    F.Fits (k*x) (k*y) a d := by
  have dn : F.den (k*x) (k*y) = k*F.den x y := by unfold den; ring
  have nu : F.num (k*x) (k*y) = k*F.num x y := by unfold num; ring
  rw [Fits,dn,nu,mul_div_mul_left _ _ hl]
  exact ⟨mul_ne_zero hl h.1,h.2⟩

lemma Fits.rotate {F : Basis} {w U : PadicAlgCl p} (j : Bool)
    (hw : w^2+w+1=0) (h : F.Fits (first j (w*U)) (second j w (w*U)) a d) :
    F.rot.Fits (first j U) (second j w U) a d := by
  have g := h.scale (root_data hw).1.val.ne
  have h3 : w^3=1 := by linear_combination (w-1)*hw
  have e1 : w*first j (w*U) = second j w U := by
    cases j <;> simp [first,second] <;> ring
  have e2 : w*second j w (w*U) = -first j U-second j w U := by
    cases j <;> simp [first,second]
    · linear_combination (1-U)*hw - U*w*h3
    · linear_combination (1+U)*hw + U*w*h3
  rw [e1,e2] at g
  have dn (X Y : PadicAlgCl p) : F.rot.den X Y = F.den Y (-X-Y) := by
    simp only [den,rot]; push_cast; ring
  have nu (X Y : PadicAlgCl p) : F.rot.num X Y = F.num Y (-X-Y) := by
    simp only [num,rot]; push_cast; ring
  rw [Fits,dn,nu]
  exact g

end Basis

theorem active_basis {w U Z : PadicAlgCl p} {m L : ℝ}
    (hw : w^2+w+1=0) (hm : 17/2 ≤ m) (hL : 1 ≤ L) (hu : L ≤ 3)
    (hz : JExact Z (m/2) (m/2-L)) (eq : U^3=(1+Z)/(1-Z)) (j : Bool) :
    ∃ i : Fin 6, (Basis.flag i).cost = (if j then 3 else 1) ∧
      (Basis.flag i).Fits (first j U) (second j w U) (activeC p j m) (activeC p j m-L) := by
  obtain ⟨W,hW,hp,h⟩ := active hw hm hL hu hz eq j
  have B : (Basis.base j).Fits (first j W) (second j w W) (activeC p j m) (activeC p j m-L) := by
    have g := And.intro hp h.bound
    cases j <;> simpa [Basis.base,Basis.Fits,Basis.den,Basis.num,cross,pivot,chart] using g
  rcases hW with rfl|rfl|rfl
  · cases j
    · exact ⟨0,by decide,B⟩
    · exact ⟨3,by decide,B⟩
  · have h₁ := Basis.Fits.rotate j hw B
    cases j
    · exact ⟨1,by decide,h₁⟩
    · exact ⟨4,by decide,h₁⟩
  · rw [sq,mul_assoc] at B
    have h₂ := Basis.Fits.rotate j hw (Basis.Fits.rotate j hw B)
    cases j
    · exact ⟨2,by decide,h₂⟩
    · exact ⟨5,by decide,h₂⟩

end QuadraticFermat.Local
