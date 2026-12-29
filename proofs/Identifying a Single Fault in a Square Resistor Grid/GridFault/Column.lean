import Lean.Elab.Command

/-!
# Integer proposals for Green columns

This file only *proposes* numerals during elaboration. No theorem assumes the
correctness of this algorithm. The kernel checks the resulting stencil, boundary
data and inequalities. Keeping the algorithm here replaces large tables of digits.
-/

namespace GridFault.Proposal

abbrev Vec := Array Int

/-- Coefficients in ascending order. Compute (X + k) p − q. -/
private def linear (p : Vec) (k : Int) (q : Vec) : Vec := Id.run do
  let mut r := #[0] ++ p
  for i in [:p.size] do
    r := r.modify i (· + k * p[i]! - q[i]?.getD 0)
  return r

/-- P₀ = 0, P₁ = 1, Pᵢ₊₁(X) = X Pᵢ(X) − Pᵢ₋₁(X). -/
private def path (n : Nat) (k : Int) : Vec := Id.run do
  let mut p := #[]
  let mut q := #[1]
  for _ in [1:n] do
    let next := linear q k p
    p := q
    q := next
  return q

/-- Form x a − y Xʲ b, then discard leading zeros. -/
private def cancel (a b : Vec) (x y : Int) (j : Nat) : Vec := Id.run do
  let mut c := (a.map (· * x)) ++ Array.replicate (b.size + j - a.size) 0
  for i in [:b.size] do
    c := c.modify (i+j) (· - y * b[i]!)
  for _ in [:c.size] do
    if c.back! != 0 then break
    c := c.pop
  return c

private def content (d : Nat) (v : Vec) : Nat :=
  v.foldl (fun g x => g.gcd x.natAbs) d

/-- Extended Euclidean algorithm modulo (X−2) Pₙ(X−4).
The two rows have residues c Pₙ and e Pₙ. Removing content keeps the
intermediate integers small. Every successful division lowers the degree. -/
private def inverse (n : Nat) : Int × Vec := Id.run do
  let mut a := linear (path n (-4)) (-2) #[]
  let mut b := path n 0
  let mut c := #[]
  let mut e := #[1]
  for _ in [:n] do
    if b.size ≤ 1 then break
    for _ in [:a.size] do
      if a.size < b.size then break
      let j := a.size - b.size
      let g := Int.gcd a.back! b.back!
      let x := b.back! / g
      let y := a.back! / g
      a := cancel a b x y j
      c := cancel c e x y j
    let t := content (content 0 a) c
    let r := a.map (· / (t : Int))
    let s := c.map (· / (t : Int))
    a := b
    b := r
    c := e
    e := s
  return (b[0]!, e)

/-- The transverse matrix has reflected endpoints. -/
def step (v u : Vec) : Vec := Id.run do
  let mut w := #[]
  for j in [:v.size] do
    w := w.push (4 * v[j]! - v[j-1]! - v[min (j+1) (v.size-1)]! - u[j]!)
  return w

/-- Evaluate Pₙ₋₁(T) Pₙ(T)⁻¹ at the first coordinate vector.
The result is a common denominator and the numerator of the first column. -/
def column (n : Nat) : Int × Vec := Id.run do
  let (d, e) := inverse n
  let zero := Array.replicate n (0 : Int)
  let mut v := zero
  for x in e.reverse do
    v := (step v zero).modify 0 (· + x)
  let mut u := zero
  for _ in [1:n-1] do
    let w := step v u
    u := v
    v := w
  let g : Int := content d.natAbs v
  let scale := if d < 0 then -g else g
  return (d / scale, v.map (· / scale))

open Lean Elab Command

/-- Produce two ordinary integer definitions. Only the later proofs validate them. -/
elab "propose_column " n:num den:ident first:ident : command => do
  let (d, v) := column n.getNat
  let vals := v.map fun x => (quote x.toNat : Term)
  elabCommand (← `(def $den : Int := $(quote d.toNat)))
  elabCommand (← `(def $first : List Int := [$vals,*]))

end GridFault.Proposal
