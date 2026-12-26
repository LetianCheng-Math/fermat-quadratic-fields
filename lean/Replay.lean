import QuadraticFermat.Index

/-!
Standalone second computation. Coefficients are in ascending order.
Unlike the search, this program divides over the integers before reducing.
No declaration from this executable is used as a theorem.
-/

namespace Replay

abbrev ZPoly := Array Int
abbrev Poly := Array Nat

def prime (s : Nat) : Bool := Id.run do
  if s < 2 then return false
  for k in [2:s] do
    if k*k > s then break
    if s%k == 0 then return false
  return true

def removeMonic (f g : ZPoly) : Option ZPoly := do
  if f.size < g.size || g.back! != 1 then return ← none
  let n := f.size + 1 - g.size
  let mut v := f
  let mut r := Array.replicate n (0 : Int)
  for i in [:n] do
    let j := n-1-i
    let c := v[j+g.size-1]!
    r := r.set! j c
    for k in [:g.size] do
      v := v.set! (k+j) (v[k+j]! - c * g[k]!)
  guard (v.all (· == 0))
  return r

/-- Expand using the binomial coefficients in ℤ, with no modular division. -/
def residual (p : Nat) (a b c : Int) : Option ZPoly := do
  let mut f : ZPoly := #[]
  let mut bin : Nat := 1
  let cp := c^p
  for j in [:p+1] do
    let term := (bin:Int) * a^j * b^(p-j)
    f := f.push ((if j == 0 || j == p then cp else 0) - term)
    bin := (bin*(p-j))/(j+1)
  if f.back! == 0 then f := f.pop
  if b == c then f ← removeMonic f #[0,1]
  if a == b then f ← removeMonic f #[1,1]
  if a == b && b == c then
    f ← removeMonic f #[1,1,1]
    if p%3 == 1 then f ← removeMonic f #[1,1,1]
  guard (f.size ≥ 3 && f.back! != 0)
  return f

def trim (v : Poly) : Poly := Id.run do
  let mut a := v
  for _ in [:v.size] do
    if a.back! != 0 then break
    a := a.pop
  return a

/-- All nonzero divisors are made monic. -/
def monic (s : Nat) (v : Poly) : Poly := Id.run do
  if v.isEmpty then return #[]
  let h := v.back!
  if h == 1 then return v
  for k in [1:s] do
    if k*h%s == 1 then return v.map fun x => k*x%s
  return #[]

def remMonic (s : Nat) (f g : Poly) : Poly := Id.run do
  if g.isEmpty then return #[]
  if f.size < g.size then return trim f
  let mut v := f
  for _ in [:f.size+1-g.size] do
    let c := v.back!
    let j := v.size-g.size
    v := v.pop
    if c != 0 then
      for i in [:g.size-1] do
        v := v.set! (i+j) ((v[i+j]! + (s-c)*g[i]!)%s)
  return trim v

def mulMod (s : Nat) (f g m : Poly) : Poly := Id.run do
  if f.isEmpty || g.isEmpty then return #[]
  let mut v := Array.replicate (f.size+g.size-1) 0
  for i in [:f.size] do
    let x := f[i]!
    if x != 0 then
      for j in [:g.size] do
        v := v.set! (i+j) (v[i+j]!+x*g[j]!)
  return remMonic s (v.map (· % s)) m

def test (p : Nat) (a b c : Int) (s : Nat) : Bool := Id.run do
  if s > 2000 || !prime s then return false
  let some z := residual p a b c | return false
  let f := z.map fun k => (k%(s:Int)).toNat
  if f.back! == 0 then return false
  let m := monic s f
  if m.isEmpty then return false
  let mut e := s*s
  let mut x : Poly := #[0,1]
  let mut t : Poly := #[1]
  for _ in [:e+1] do
    if e == 0 then break
    if e%2 == 1 then t := mulMod s t x m
    e := e/2
    if e > 0 then x := mulMod s x x m
  if t.isEmpty then t := t.push 0
  if t.size == 1 then t := t.push 0
  t := t.set! 1 ((t[1]! + (s-1))%s)
  let mut r := trim t
  let mut d := m
  for _ in [:m.size+1] do
    if r.isEmpty then return d.size == 1
    let g := monic s r
    if g.isEmpty then return false
    r := remMonic s d g
    d := g
  return false

end Replay

open Replay QuadraticFermat

def main (args : List String) : IO Unit := do
  let [path] := args | throw (IO.userError "Expected one CSV file")
  let file ← IO.FS.Handle.mk path .read
  unless (← file.getLine).trimAscii == "p,a,b,c,s".toSlice do throw (IO.userError "Missing header")
  let mut total := 0
  let mut largest := 0
  for p in [17:127] do
    if !prime p then continue
    let mut cnt := 0
    for C in [1:limit p + 1] do
      let c : Int := C
      for B in [1:C+1] do
        for A in [1:B+1] do
          if Nat.gcd (Nat.gcd A B) C != 1 then continue
          for a in [-(A:Int), (A:Int)] do
            for b in [-(B:Int), (B:Int)] do
              if a == c && b != a then continue
              let row := (← file.getLine).trimAscii.toString
              let [_,_,_,_,last] := row.splitOn "," | throw (IO.userError "Malformed record")
              let some s := last.toNat? | throw (IO.userError "Missing prime")
              unless row == s!"{p},{a},{b},{c},{s}" do
                throw (IO.userError s!"Wrong or missing record at {p},{a},{b},{c}")
              unless test p a b c s do throw (IO.userError s!"Rejected {row}")
              cnt := cnt+1
              largest := max largest s
    total := total+cnt
    IO.println s!"p={p} limit={limit p} checked={cnt}"
  unless (← file.getLine).isEmpty do throw (IO.userError "Unexpected trailing record")
  IO.println s!"Total {total}. Largest witness {largest}."
