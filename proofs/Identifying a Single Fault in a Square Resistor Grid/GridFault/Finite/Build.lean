import GridFault.Finite.Separation
import GridFault.Column

/-!
# From computed proposals to closed proofs

The elaborator constructs a first column and an ordering. These carry no authority.
For each side, `accepts` checks the field and `part` checks each consecutive block.
`Path.full` consumes the resulting strict chain. All arithmetic checks use the kernel.
-/

namespace Fault.Grid.Pack

/-- Coverage of physical side lengths from `lo` (inclusive) to `hi` (exclusive). -/
def Range (lo hi : ℕ) := ∀ {m : ℕ}, lo ≤ m+2 → m+2 < hi → Claim m

theorem Range.empty (lo : ℕ) : Range lo lo := by
  intro m a b
  omega

theorem Range.step {lo m : ℕ} (h : Range lo (m+2)) (p : Claim m) :
    Range lo (m+3) := by
  intro k a b
  rcases lt_or_eq_of_le (show k ≤ m by omega) with l | rfl
  · exact h a (by omega)
  exact p

end Fault.Grid.Pack

namespace GridFault.Proposal
open Lean Elab Command Fault.Grid Fault.Grid.Pack

/-- Rounding to a common power-of-two scale simplifies arithmetic in the kernel. -/
private def approximate (n : Nat) : Nat × Array (Array Nat) := Id.run do
  let (d, a) := column n
  let s := 3 * n
  let mag : Nat := 1 <<< (s + 96)
  let mut y := a.map fun x => (2 * (mag : Int) * x + d) / (2 * d)
  let seed := y.foldr (fun z acc => z.toNat + (acc <<< (s + 100))) 0
  let zero := Array.replicate n (0 : Nat)
  let mut g := #[zero]
  let mut x := (Array.replicate n (0 : Int)).set! 0 mag
  for _ in [1:n] do
    g := g.push (y.map (·.toNat >>> s))
    let next := step y x
    x := y
    y := next
  return (seed, g.push zero)

/-- Sort rational estimates by cross multiplication. Even labels denote horizontal
edges. The odd label immediately following each one denotes its transpose. -/
private def order (n t : Nat) (g : Array (Array Nat)) : Array Nat := Id.run do
  let mut scores : Array (Nat × Nat × Nat) := #[]
  for j in [:n] do
    for i in [1:n] do
      let a := (g[i]!)[j]!
      let b := (g[n-i]!)[j]!
      let c := (g[i]!)[n-1-j]!
      let d := (g[n-i]!)[n-1-j]!
      let e := a + b
      let f := distance a c
      let (z, w) := if n % 2 == 0 then (distance b d, c + d) else
        (distance ((g[i-1]!)[j]! + (g[i+1]!)[j]! + d) a,
         distance ((g[i]!)[j-1]! + (g[i]!)[min (n-1) (j+1)]! + d) a)
      scores := scores.push (t*e + f, e + f + z, scores.size)
      scores := scores.push (t*f + e, e + f + w, scores.size)
  let sorted := scores.qsort fun (a, b, _) (c, d, _) => a * d < c * b
  return sorted.map (·.2.2)

/-- Adjacent blocks share their endpoint. Split the chain in a balanced tree. -/
private def chainTerm (pass : Ident) (t : Nat) (labels : Array Nat)
    (lo hi : Nat) (fuel : Nat) : CommandElabM Term := do
  match fuel with
  | 0 => throwError "too many blocks"
  | k+1 =>
    if hi - lo ≤ 256 then
      let block := labels.extract lo (hi+1)
      let bits := block.foldr (fun x acc => x + (acc <<< 16)) 0
      `(part $pass $(quote t) $(quote labels[lo]!) $(quote labels[hi]!)
          $(quote (hi - lo)) $(quote bits) (by decide +kernel))
    else
      let mid := (hi + lo) / 2
      let a ← chainTerm pass t labels lo mid k
      let b ← chainTerm pass t labels mid hi k
      `(Path.add $a $b)

/-- Submit a seed, a residual check and an order certificate for side `n`. -/
private def certifySide (n : Nat) : CommandElabM Ident := do
  let (s, g) := approximate n
  let t := if n % 2 == 0 then 3 else 2
  let labels := order n t g
  let seed := mkIdent (.mkSimple s!"seed{n}")
  let pass := mkIdent (.mkSimple s!"pass{n}")
  let side := mkIdent (.mkSimple s!"side{n}")
  let m := quote (n-2)
  elabCommand (← `(private def $seed : Nat := $(quote s)))
  elabCommand (← `(private theorem $pass : accepts $m $seed = true := by decide +kernel))
  let path ← chainTerm pass t labels 0 (labels.size - 1) 16
  elabCommand (← `(private theorem $side : Claim $m :=
    Path.full $path (by decide +kernel)))
  return side

/-- The output theorem has a transparent statement regardless of the generated data. -/
elab "certify_sides " lo:num " to " hi:num " as " name:ident : command => do
  let a := lo.getNat
  let b := hi.getNat
  unless 2 ≤ a ∧ a ≤ b ∧ 2*b*(b-1) ≤ 65536 do
    throwError "invalid range for 16-bit edge labels"
  let mut proof ← `(Range.empty $lo)
  for n in [a:b+1] do
    let p ← certifySide n
    proof ← `(Range.step $proof $p)
  elabCommand (← `(theorem $name : Range $lo $(quote (b+1)) := $proof))

end GridFault.Proposal
