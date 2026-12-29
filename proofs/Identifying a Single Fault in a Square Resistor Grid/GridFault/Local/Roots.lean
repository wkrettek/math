import Lean.Elab.Command
import GridFault.Local.Polynomial

/-!
# Active roots and their signs at 257
-/

namespace Fault.Lattice.Mask

/-! ## Certificates for powers modulo the residual factors

Repeated squaring proposes each quotient and remainder. The equations in
`run` are checked independently, including the final scalar, by the kernel.
-/

private def reduceSquare (f v : Vec) (bit : Bool) : Vec × Vec := Id.run do
  let n := v.length
  let mut a := (square v bit).toArray
  let mut q := Array.replicate (a.size - n) (0 : ℤ)
  let coeff := f.toArray
  for j in [:q.size] do
    let i := q.size - j - 1
    let x := a[n + i]! % 257
    q := q.set! i x
    for k in [:n+1] do
      a := a.modify (i + k) (· - x * coeff[k]!)
  return (q.toList, modP (a.extract 0 n).toList)

private def powerRows (f : Vec) : List Row := Id.run do
  let n := f.length - 1
  let e := (257^n - 1) / 4
  let mut v := 1 :: List.replicate (n-1) 0
  let mut rows := #[]
  for j in [:e.log2+1] do
    let bit := e.testBit (e.log2 - j)
    let (q, w) := reduceSquare f v bit
    rows := rows.push (bit, q, w)
    v := w
  return rows.toList

open Lean Elab Command

private def vectorLit (v : Vec) : CommandElabM Term := do
  let elems := v.toArray.map fun x => (quote x.toNat : Term)
  `([$elems,*])

/-- Break a long exponent into small blocks to bound peak memory during reduction. -/
elab "check_power " i:num " of " factor:ident " as " result:ident : command => do
  let some f := [f0, f1, f2, f3, f4, f5, f6][i.getNat]?
    | throwError "unknown residual factor"
  let data := (powerRows f).toArray
  let mut state ← `((0, $(← vectorLit (1 :: List.replicate (f.length - 2) 0))))
  let mut exponent : Nat := 0
  let mut proof : Option Term := none
  for j in [0:data.size:16] do
    let block := data.extract j (j + 16)
    let rows ← block.mapM fun (b, q, v) => do
      `(($(quote b), $(← vectorLit q), $(← vectorLit v)))
    for row in block do
      exponent := shift exponent row.1
    let next ← `(($(quote exponent), $(← vectorLit block.back!.2.2)))
    let values := mkIdent (.mkSimple s!"rows{i.getNat}_{j}")
    let part := mkIdent (.mkSimple s!"block{i.getNat}_{j}")
    elabCommand (← `(private def $values : List Row := [$rows,*]))
    elabCommand (← `(private theorem $part : Check $factor $state $next :=
      cert (l := $values) (by decide +kernel)))
    proof ← match proof with
      | none => pure (some (← `($part)))
      | some prev => pure (some (← `(Check.join $prev $part)))
    state := next
  let some h := proof | throwError "empty exponent"
  let initialState ← `((0, $(← vectorLit (1 :: List.replicate (f.length - 2) 0))))
  elabCommand (← `(private theorem $result : Check $factor $initialState $state := $h))

set_option maxRecDepth 100000
set_option maxHeartbeats 200000000

check_power 2 of f2 as reduced2

theorem val2 {K : Type} [Field K] [CharP K 257] {z : K} (e : ev z f2 = 0) :
    z ^ ((257^3 - 1 : ℕ) / 4) = (1 : K) := by
  simpa only [Int.cast_ofNat, Int.cast_one] using
    initial (z := z) (f := f2) (e := (257^3 - 1 : ℕ) / 4) (c := 1) (d := 2)
      reduced2 e

check_power 3 of f3 as reduced3

theorem val3 {K : Type} [Field K] [CharP K 257] {z : K} (e : ev z f3 = 0) :
    z ^ ((257^3 - 1 : ℕ) / 4) = (16 : K) := by
  simpa only [Int.cast_ofNat, Int.cast_one] using
    initial (z := z) (f := f3) (e := (257^3 - 1 : ℕ) / 4) (c := 16) (d := 2)
      reduced3 e

check_power 4 of f4 as reduced4

theorem val4 {K : Type} [Field K] [CharP K 257] {z : K} (e : ev z f4 = 0) :
    z ^ ((257^4 - 1 : ℕ) / 4) = (16 : K) := by
  simpa only [Int.cast_ofNat, Int.cast_one] using
    initial (z := z) (f := f4) (e := (257^4 - 1 : ℕ) / 4) (c := 16) (d := 3)
      reduced4 e

check_power 5 of f5 as reduced5

theorem val5 {K : Type} [Field K] [CharP K 257] {z : K} (e : ev z f5 = 0) :
    z ^ ((257^22 - 1 : ℕ) / 4) = (241 : K) := by
  simpa only [Int.cast_ofNat, Int.cast_one] using
    initial (z := z) (f := f5) (e := (257^22 - 1 : ℕ) / 4) (c := 241) (d := 21)
      reduced5 e

check_power 6 of f6 as reduced6

theorem val6 {K : Type} [Field K] [CharP K 257] {z : K} (e : ev z f6 = 0) :
    z ^ ((257^26 - 1 : ℕ) / 4) = (256 : K) := by
  simpa only [Int.cast_ofNat, Int.cast_one] using
    initial (z := z) (f := f6) (e := (257^26 - 1 : ℕ) / 4) (c := 256) (d := 25)
      reduced6 e

end Fault.Lattice.Mask

noncomputable section

/- The sign of a quadratic character records the exact power of two in the active frequency. -/
namespace Fault.Lattice.Mask
open Arithmetic Deep

variable {K : Type} [Field K] [CharP K 257] [Fact (Nat.Prime 257)]
    {x y : K} {u d k : ℕ}

def delta (x : K) := tr x - 2

omit [CharP K 257] [Fact (Nat.Prime 257)] in
theorem delta_mul (hx : x ≠ 0) : delta x * x = (x - 1)^2 := by
  unfold delta tr
  linear_combination inv_mul_cancel₀ hx

omit [Fact (Nat.Prime 257)] in
theorem char257 (K : Type) [Field K] [CharP K 257] : (257 : K) = 0 :=
  by simpa using CharP.cast_eq_zero K 257

omit [Fact (Nat.Prime 257)] in
theorem minus (K : Type) [Field K] [CharP K 257] : (-1 : K) ≠ 1 := by
  have h : (2 : K) ≠ 0 := by
    exact_mod_cast (show ((2 : ℕ) : K) ≠ 0 from mt (CharP.cast_eq_zero_iff K 257 2).mp (by decide))
  intro e
  exact h (by linear_combination -e)

omit [CharP K 257] [Fact (Nat.Prime 257)] in
theorem trace_pair (hx : x ≠ 0) (hy : y ≠ 0) (e : tr y = tr x) : y = x ∨ y * x = 1 := by
  have v : (y - x) * (y * x - 1) = 0 := by
    unfold tr at e
    field_simp at e
    linear_combination e
  exact (mul_eq_zero.mp v).imp sub_eq_zero.mp sub_eq_zero.mp

omit [Fact (Nat.Prime 257)] in
theorem nontrivial (a : x^(128 * u) = -1) : x ≠ 0 ∧ x ≠ 1 ∧ delta x ≠ 0 := by
  have hu : u ≠ 0 := by intro g; rw [g, mul_zero, pow_zero] at a; exact minus K a.symm
  have n : x ≠ 0 := by
    intro e; rw [e, zero_pow (by positivity : 128 * u ≠ 0)] at a; exact (neg_ne_zero.mpr one_ne_zero) a.symm
  have w : x ≠ 1 := by intro e; rw [e, one_pow] at a; exact minus K a.symm
  refine ⟨n, w, fun h => ?_⟩
  exact pow_ne_zero 2 (sub_ne_zero.mpr w) (by rw [← delta_mul n, h, zero_mul])

theorem trace_field (a : x^(128 * u) = -1) (h : 257^d = 2 * k + 1) (e : Even k)
    (z : delta x^(2 * k) = 1) : x^(2 * k) = 1 := by
  have nx := (nontrivial a).1
  let F := iterateFrobenius K 257 d
  have w : F (delta x) = delta x := by
    change delta x^(257^d) = delta x
    rw [h, pow_succ, z, one_mul]
  simp only [delta, tr, map_add, map_inv₀, map_sub, map_ofNat, sub_left_inj] at w
  rcases trace_pair nx ((map_ne_zero F).mpr nx) w with l|l
  · change x^(257^d) = x at l
    rw [h, pow_succ] at l
    exact mul_right_cancel₀ nx (by rwa [one_mul])
  change x^(257^d) * x = 1 at l
  rw [← pow_succ, h, show 2 * k + 1 + 1 = 2 * (k + 1) by ring] at l
  have t : x^(2 * (k + 1) * (64 * u)) = 1 := by rw [pow_mul, l, one_pow]
  rw [show 2 * (k + 1) * (64 * u) = 128 * u * (k + 1) by ring, pow_mul, a,
    (e.add_one).neg_one_pow] at t
  exact (minus K t).elim

theorem sign (a : x^(128 * u) = -1) (o : Odd u) (h : 257^d = 2 * (128 * k) + 1)
    (z : delta x^(2 * (128 * k)) = 1) : delta x^(128 * k) = (-1 : K)^k := by
  have hx := nontrivial a
  have r := trace_field a h (by exact ⟨64 * k, by omega⟩) z
  have q : (x - 1)^(2 * (128 * k)) = 1 := by
    have w : iterateFrobenius K 257 d x = x := by
      change x^(257^d) = x; rw [h, pow_succ, r, one_mul]
    have v : (x - 1)^(257^d) = x - 1 := by
      change iterateFrobenius K 257 d (x - 1) = x - 1
      rw [map_sub, w, map_one]
    rw [h, pow_succ] at v
    exact mul_right_cancel₀ (sub_ne_zero.mpr hx.2.1) (by rwa [one_mul])
  have L := congrArg (fun b => b^(128 * k)) (delta_mul hx.1)
  simp only [mul_pow, ← pow_mul, q] at L
  have w := congrArg (fun b => b^u) L
  have t : (delta x^(128 * k))^u = delta x^(128 * k) := by
    obtain ⟨v, hv⟩ := o
    conv_lhs => rw [hv, pow_succ, pow_mul _ 2 v, ← pow_mul _ (128 * k) 2, mul_comm _ 2, z, one_pow, one_mul]
  change (delta x^(128 * k) * x^(128 * k))^u = (1 : K)^u at w
  rw [mul_pow, t, ← pow_mul, show 128 * k * u = 128 * u * k by ring, pow_mul x (128 * u), a, one_pow] at w
  apply mul_right_cancel₀ (pow_ne_zero k (neg_ne_zero.mpr one_ne_zero))
  rw [w, ← mul_pow, neg_mul_neg, one_mul, one_pow]

end Fault.Lattice.Mask

/- Two small factors force order divisible by 43 on one of the two axes. -/
namespace Fault.Lattice.Mask
open Deep
set_option maxRecDepth 30000
set_option maxHeartbeats 6000000
variable {K : Type} [Field K] [CharP K 257] {x : K} {u : ℕ}

omit [CharP K 257] in
theorem coprime43 (a : x^(256 * u) = 1) (h : Nat.Coprime 43 u) (v : x^33024 = 1) :
    x^768 = 1 := by
  have e : (x^768)^43 = 1 := by rw [← pow_mul]; exact v
  have f : (x^768)^u = 1 := by
    rw [← pow_mul, show 768 * u = 256 * u * 3 by ring, pow_mul, a, one_pow]
  have r := pow_gcd_eq_one _ e f
  rwa [h.gcd_eq_one, pow_one] at r

def g0 : Vec := [1, 69, 1]
private def cg0e768 : List Row :=
  [(true, [0, 0], [0, 1]),
   (true, [188, 1], [69, 134]),
   (false, [223], [169, 21]),
   (false, [184], [107, 56]),
   (false, [52], [89, 172]),
   (false, [29], [182, 88]),
   (false, [34], [194, 131]),
   (false, [199], [172, 89]),
   (false, [211], [75, 123]),
   (false, [223], [5, 236])]

theorem g0e768 (r : ev x g0 = 0) : x^768 = ev x [5, 236] := by
  have t : Check g0 (0, [1, 0]) (768, [5, 236]) := cert (l := cg0e768) (by decide +kernel)
  exact (t x r (by simp [ev])).symm

private def cg0e1536 : List Row :=
  [(true, [0, 0], [0, 1]),
   (true, [188, 1], [69, 134]),
   (false, [223], [169, 21]),
   (false, [184], [107, 56]),
   (false, [52], [89, 172]),
   (false, [29], [182, 88]),
   (false, [34], [194, 131]),
   (false, [199], [172, 89]),
   (false, [211], [75, 123]),
   (false, [223], [5, 236]),
   (false, [184], [98, 201])]

theorem g0e1536 (r : ev x g0 = 0) : x^1536 = ev x [98, 201] := by
  have t : Check g0 (0, [1, 0]) (1536, [98, 201]) := cert (l := cg0e1536) (by decide +kernel)
  exact (t x r (by simp [ev])).symm

private def cg0e33024 : List Row :=
  [(true, [0, 0], [0, 1]),
   (false, [1], [256, 188]),
   (false, [135], [123, 75]),
   (false, [228], [252, 148]),
   (false, [59], [223, 103]),
   (false, [72], [56, 107]),
   (false, [141], [168, 199]),
   (true, [256, 23], [1, 0]),
   (false, [0], [1, 0]),
   (false, [0], [1, 0]),
   (false, [0], [1, 0]),
   (false, [0], [1, 0]),
   (false, [0], [1, 0]),
   (false, [0], [1, 0]),
   (false, [0], [1, 0]),
   (false, [0], [1, 0])]

theorem g0e33024 (r : ev x g0 = 0) : x^33024 = ev x [1, 0] := by
  have t : Check g0 (0, [1, 0]) (33024, [1, 0]) := cert (l := cg0e33024) (by decide +kernel)
  exact (t x r (by simp [ev])).symm

theorem reject0 (a : x^(256 * u) = 1) (h : Nat.Coprime 43 u) (r : ev x g0 = 0) : False := by
  have e : x^768 = 1 := coprime43 a h (by rw [g0e33024 r]; simp [ev])
  have v : x^1536 + 1 - 174 * x^768 = 0 := by
    rw [g0e1536 r, g0e768 r]
    simp only [ev, Int.cast_ofNat, Int.cast_one, Int.cast_zero]
    linear_combination ((-3) * x^0 + (-159) * x^1) * char257 K
  rw [show (1536 : ℕ) = 768 * 2 by decide, pow_mul, e] at v
  have t : ((172 : ℕ) : K) = 0 := by
    push_cast
    linear_combination -v
  exact (by decide : ¬257 ∣ 172) ((CharP.cast_eq_zero_iff K 257 _).mp t)

def g1 : Vec := [1, 68, 90, 68, 1]
private def cg1e768 : List Row :=
  [(true, [0, 0, 0, 0], [0, 1, 0, 0]),
   (true, [0, 0, 0, 0], [0, 0, 0, 1]),
   (false, [165, 189, 1], [92, 156, 53, 229]),
   (false, [152, 3, 13], [88, 118, 145, 151]),
   (false, [202, 113, 185], [89, 237, 31, 152]),
   (false, [226, 141, 231], [242, 206, 174, 40]),
   (false, [14, 210, 58], [211, 111, 30, 175]),
   (false, [109, 191, 42], [208, 175, 85, 110]),
   (false, [139, 53, 21], [206, 73, 249, 236]),
   (false, [141, 160, 184], [147, 25, 124, 197])]

theorem g1e768 (r : ev x g1 = 0) : x^768 = ev x [147, 25, 124, 197] := by
  have t : Check g1 (0, [1, 0, 0, 0]) (768, [147, 25, 124, 197]) := cert (l := cg1e768) (by decide +kernel)
  exact (t x r (by simp [ev])).symm

private def cg1e1536 : List Row :=
  [(true, [0, 0, 0, 0], [0, 1, 0, 0]),
   (true, [0, 0, 0, 0], [0, 0, 0, 1]),
   (false, [165, 189, 1], [92, 156, 53, 229]),
   (false, [152, 3, 13], [88, 118, 145, 151]),
   (false, [202, 113, 185], [89, 237, 31, 152]),
   (false, [226, 141, 231], [242, 206, 174, 40]),
   (false, [14, 210, 58], [211, 111, 30, 175]),
   (false, [109, 191, 42], [208, 175, 85, 110]),
   (false, [139, 53, 21], [206, 73, 249, 236]),
   (false, [141, 160, 184], [147, 25, 124, 197]),
   (false, [144, 147, 2], [134, 238, 245, 97])]

theorem g1e1536 (r : ev x g1 = 0) : x^1536 = ev x [134, 238, 245, 97] := by
  have t : Check g1 (0, [1, 0, 0, 0]) (1536, [134, 238, 245, 97]) := cert (l := cg1e1536) (by decide +kernel)
  exact (t x r (by simp [ev])).symm

private def cg1e33024 : List Row :=
  [(true, [0, 0, 0, 0], [0, 1, 0, 0]),
   (false, [0, 0, 0], [0, 0, 1, 0]),
   (false, [1, 0, 0], [256, 189, 167, 189]),
   (false, [159, 40, 255], [99, 78, 112, 156]),
   (false, [231, 224, 178], [61, 26, 27, 131]),
   (false, [99, 224, 199], [24, 71, 189, 92]),
   (false, [123, 209, 240], [196, 232, 156, 96]),
   (true, [212, 221, 18, 221], [45, 135, 21, 69]),
   (false, [24, 143, 135], [202, 95, 129, 20]),
   (false, [14, 62, 143], [184, 101, 10, 143]),
   (false, [203, 128, 146], [243, 106, 125, 117]),
   (false, [172, 211, 68], [24, 31, 199, 250]),
   (false, [3, 50, 49], [59, 206, 112, 111]),
   (false, [83, 184, 242], [57, 233, 219, 22]),
   (false, [166, 111, 227], [256, 0, 0, 0]),
   (false, [0, 0, 0], [1, 0, 0, 0])]

theorem g1e33024 (r : ev x g1 = 0) : x^33024 = ev x [1, 0, 0, 0] := by
  have t : Check g1 (0, [1, 0, 0, 0]) (33024, [1, 0, 0, 0]) := cert (l := cg1e33024) (by decide +kernel)
  exact (t x r (by simp [ev])).symm

theorem reject1 (a : x^(256 * u) = 1) (h : Nat.Coprime 43 u) (r : ev x g1 = 0) : False := by
  have e : x^768 = 1 := coprime43 a h (by rw [g1e33024 r]; simp [ev])
  have v : x^1536 + 1 - 174 * x^768 = 0 := by
    rw [g1e1536 r, g1e768 r]
    simp only [ev, Int.cast_ofNat, Int.cast_one, Int.cast_zero]
    linear_combination ((-99) * x^0 + (-16) * x^1 + (-83) * x^2 + (-133) * x^3) * char257 K
  rw [show (1536 : ℕ) = 768 * 2 by decide, pow_mul, e] at v
  have t : ((172 : ℕ) : K) = 0 := by
    push_cast
    linear_combination -v
  exact (by decide : ¬257 ∣ 172) ((CharP.cast_eq_zero_iff K 257 _).mp t)

end Fault.Lattice.Mask

/- The complementary traces exclude the two small factors, leaving just the split ground-field pair. -/
namespace Fault.Lattice.Mask
open Arithmetic Deep

variable {K : Type} [Field K] [CharP K 257] {x y : K} {u : ℕ}

theorem small0 (a : x^(256 * u) = 1) (h : Nat.Coprime 43 u) (n : 0 < u) :
    delta x + 71 ≠ 0 := by
  intro w
  apply reject0 a h
  have b := delta_mul (power_unit (by positivity) a)
  simp only [g0, ev, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  linear_combination x * w - b

theorem small1 (a : x^(256 * u) = 1) (h : Nat.Coprime 43 u) (n : 0 < u) :
    delta x^2 + 72 * delta x + 228 ≠ 0 := by
  intro w
  apply reject1 a h
  have b := delta_mul (power_unit (by positivity) a)
  simp only [g1, ev, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  linear_combination x^2 * w - (delta x * x + (x - 1)^2 + 72 * x) * b

theorem no0 (a : x^(256 * u) = 1) (b : y^(256 * u) = 1) (h : Nat.Coprime 43 u) (n : 0 < u)
    (e : delta y = -delta x) : ev (delta x^2) f0 ≠ 0 := by
  intro r
  simp only [ev, f0, Int.cast_ofNat, Int.cast_zero, Int.cast_one] at r
  apply mul_ne_zero (small0 a h n) (small0 b h n)
  rw [e]
  linear_combination -r + 20 * char257 K

theorem no1 (a : x^(256 * u) = 1) (b : y^(256 * u) = 1) (h : Nat.Coprime 43 u) (n : 0 < u)
    (e : delta y = -delta x) : ev (delta x^2) f1 ≠ 0 := by
  intro r
  simp only [ev, f1, Int.cast_ofNat, Int.cast_zero, Int.cast_one] at r
  apply mul_ne_zero (small1 a h n) (small1 b h n)
  rw [e]
  linear_combination r + (202 - 19 * delta x^2) * char257 K

theorem ground [Fact (Nat.Prime 257)] (nx : x ≠ 0) (e : ev (delta x^2) [84, 1] = 0) :
    x^256 = 1 := by
  simp only [ev, Int.cast_ofNat, Int.cast_zero, Int.cast_one] at e
  have q : (delta x - 78) * (delta x + 78) = 0 := by linear_combination e - 24 * char257 K
  have b := delta_mul nx
  have hx : x = 131 ∨ x = 206 ∨ x = 33 ∨ x = 148 := by
    rcases mul_eq_zero.mp q with t|t
    · have r : (x - 131) * (x - 206) = 0 := by
        linear_combination x * t - b + (105 - x) * char257 K
      rcases mul_eq_zero.mp r with v|v
      · exact .inl (sub_eq_zero.mp v)
      · exact .inr (.inl (sub_eq_zero.mp v))
    · have r : (x - 33) * (x - 148) = 0 := by
        linear_combination x * t - b + (19 - x) * char257 K
      exact .inr (.inr ((mul_eq_zero.mp r).imp sub_eq_zero.mp sub_eq_zero.mp))
  have t : frobenius K 257 x = x := by
    rcases hx with h|h|h|h <;> rw [h, map_ofNat]
  apply mul_right_cancel₀ nx
  rw [← pow_succ, one_mul]
  exact t

end Fault.Lattice.Mask

/- A nonsquare trace offset over a quadratic subfield is incompatible with the exact required two-part. -/
namespace Fault.Lattice.Mask
open Arithmetic Deep

variable {K : Type} [Field K] [CharP K 257] [Fact (Nat.Prime 257)]
    {x c : K} {u d k l e : ℕ}

/-- Over a field whose order is one modulo 256, the sign at half the
multiplicative order is forced by the active boundary character. -/
theorem half (a : x^(128 * u) = -1) (o : Odd u) (v : delta x^(128 * k) = c)
    (e : c^2 = 1) (h : 257^d = 2 * (128 * k) + 1) : c = (-1 : K)^k := by
  rw [← v]
  apply sign a o h
  rw [mul_comm 2, pow_mul, v, e]

theorem quartic_sign (a : x^(128 * u) = -1) (o : Odd u)
    (v : (delta x^2)^e = c) (r : 2 * e = 128 * k)
    (h : 257^d = 2 * (128 * k) + 1) (w : c^2 = 1) : c = (-1 : K)^k := by
  rw [← pow_mul, r] at v
  exact half a o v w h

theorem nonsquare (a : x^(128 * u) = -1) (o : Odd u)
    (v : (delta x^2)^e = c) (w : c^2 = -1)
    (h : 257^d = 4 * e + 1) : False := by
  have u : delta x^(4 * e) = -1 := by
    rw [show 4 * e = 2 * e * 2 by ring, pow_mul, pow_mul, v, w]
  have hq : 256 ∣ 257^d - 1 := by
    have g : 257^d ≡ 1 [MOD 256] := by
      simpa using (show 257 ≡ 1 [MOD 256] by decide).pow d
    exact (Nat.modEq_iff_dvd' (by omega : 1 ≤ 257^d)).mp g.symm
  obtain ⟨b, hb⟩ : 64 ∣ e := by omega
  have r : Odd (2 * e + 1) := ⟨_, rfl⟩
  have q : delta x^(128 * (2 * b * (2 * e + 1))) = -1 := by
    rw [show 128 * (2 * b * (2 * e + 1)) = 4 * e * (2 * e + 1) by rw [hb]; ring, pow_mul, u, r.neg_one_pow]
  have s := half (d := d * 2) a o q (by norm_num) (by
    rw [pow_mul, h, hb]
    ring)
  rw [pow_mul, pow_mul, neg_sq, one_pow, one_pow] at s
  exact minus K (by simpa only [one_pow] using s)

omit [Fact (Nat.Prime 257)] in
theorem m16 (K : Type) [Field K] [CharP K 257] : (16 : K)^2 = -1 := by
  linear_combination char257 K

omit [Fact (Nat.Prime 257)] in
theorem m241 (K : Type) [Field K] [CharP K 257] : (241 : K)^2 = -1 := by
  linear_combination 226 * char257 K

omit [Fact (Nat.Prime 257)] in
theorem m256 (K : Type) [Field K] [CharP K 257] : (256 : K) = -1 := by
  linear_combination char257 K

end Fault.Lattice.Mask

/- When an array changes sign over a half-period, only active trace pairs enter the double pole test. -/
namespace Fault.Lattice.Mask
open Arithmetic Finset Deep

variable {K : Type} [Field K] {p m u n : ℕ} {f : Tile ℝ} {r : K}

def Block (K : Type) [Field K] (p : ℕ) [Fact p.Prime] (m u n : ℕ) :=
    ∀ x y : K, x^(m * u) = 1 → y^(m * u) = 1 → (x^n = -1 ∨ y^n = -1) →
      tr x + tr y = 4 → substZ (tr x) (digit p) = 0 → substZ (tr y) (digit p) = 0 →
      x^m = 1 ∧ y^m = 1

private theorem curve {x y : K} {f : Tile K} (hm : 0 < m) (hx : x^m = 1) (hy : y^m = 1) (q : Period m f)
    {i j : ℕ} (e : listen m x y f i j ≠ 0) (g : ∀ i j, force f i j = 0) :
    x + x⁻¹ + (y + y⁻¹) = 4 := by
  have v := listen_zero _ g m x y i j
  rw [listen_force, force] at v
  simp only [show i + 2 = i + 1 + 1 from rfl, show j + 2 = j + 1 + 1 from rfl, listen_x hm hx q,
    listen_y hm hy q] at v
  have c : (4 * x * y - y - x^2 * y - x - x * y^2) * listen m x y f i j = 0 := by
    rw [← v]; ring
  have w := (mul_eq_zero.mp c).resolve_right e
  have nx := power_unit hm hx
  have ny := power_unit hm hy
  field_simp
  symm
  apply sub_eq_zero.mp
  rw [← w]
  ring

theorem active_integral [IsAlgClosed K] [CharP K p] [hp : Fact p.Prime]
    (q : Root (m * u) r) (hc : p.Coprime (m * u)) (b : Block K p m u n) (anti : Anti n f)
    (hf : Period (m * u) f) (g : ∀ i j, Regular p (force f i j))
    (w : ∀ i j, stack m u f i j = 0) (i j : ℕ) : Regular p ((p : ℝ) * f i j) := by
  classical
  have hu : (u : K) ≠ 0 := mt (CharP.cast_eq_zero_iff K p u).mp
    (hp.out.coprime_iff_not_dvd.mp (Nat.coprime_mul_iff_right.mp hc).2)
  let a : Fin (m * u) × Fin (m * u) → ℝ := fun w => (p : ℝ) * f w.1.val w.2.val
  rw [← hf.reduce i j]
  change Regular p (a (flat q.mp i j))
  apply integral_of_null (K := K) hp.out
  intro y hy
  let v : Tile K := fun a b => y (flat q.mp a b)
  have t : Period (m * u) v := flat_period _ _
  have h (c d) : Twin a y ((p : ℝ) * f c d) (v c d) := by
    have ha : a (flat q.mp c d) = (p : ℝ) * f c d := congrArg ((p : ℝ)*·) (hf.reduce c d)
    rw [← ha]
    exact Twin.base a y _
  have z (i j) : stack m u v i j = 0 := by
    have e : ∑ k ∈ range u, ∑ l ∈ range u, (p : ℝ) * f (i + m * k) (j + m * l) = 0 := by
      simp only [← mul_sum]
      change (p : ℝ) * stack m u f i j = 0
      rw [w, mul_zero]
    exact (Twin.sum _ (fun k => Twin.sum _ fun l => h (i + m * k) (j + m * l))).eq_zero hy e
  intro k
  have eq : flat q.mp k.1.val k.2.val = k := by simp [flat, Nat.mod_eq_of_lt]
  rw [← eq]
  generalize k.1.val = s
  generalize k.2.val = l
  change v s l = 0
  by_contra ne
  obtain ⟨x, y', hx, hy', e⟩ := q.hear_pair ne
  have ex := detect q.mp hc hf g t hy h hx e
  have eg : ∀ i j, Regular p (force (flipA f) i j) := by
    intro i j; rw [flip_force]; exact g _ _
  have ev : listen (m * u) y' x (flipA v) l s ≠ 0 := by rw [flip_listen]; exact e
  have ey := detect q.mp hc (flip_period hf) eg
    (flip_period t) hy (fun i j => h j i) hy' ev
  have av : Anti n v := by
    rcases anti with w|w
    · exact .inl fun i j => ((h _ _).add (h _ _)).eq_zero hy (by rw [← mul_add, w, mul_zero])
    · exact .inr fun i j => ((h _ _).add (h _ _)).eq_zero hy (by rw [← mul_add, w, mul_zero])
  have ar : x^n = -1 ∨ y'^n = -1 := by
    rcases av.listen (m * u) x y' with g|g
    · left
      apply mul_right_cancel₀ e
      rw [neg_one_mul]
      have a := g s l
      rw [← Nat.add_zero l, listen_shift q.mp hx hy' t, pow_zero, mul_one, Nat.add_zero] at a
      exact eq_neg_of_add_eq_zero_left a
    · right
      apply mul_right_cancel₀ e
      rw [neg_one_mul]
      have a := g s l
      rw [← Nat.add_zero s, listen_shift q.mp hx hy' t, pow_zero, one_mul, Nat.add_zero] at a
      exact eq_neg_of_add_eq_zero_left a
  have lap (i j) : force v i j = 0 := by
    apply (((((h _ _).four.sub (h _ _)).sub (h _ _)).sub (h _ _)).sub (h _ _)).vanish hy
    convert (Regular.nat p p).mul (g i j) using 1
    unfold force
    ring
  obtain ⟨fx, fy⟩ := b x y' hx hy' ar (curve q.mp hx hy' t e lap) ex ey
  have test := listen_zero _ z (m * u) x y' s l
  rw [listen_stack] at test
  simp only [stack, listen_shift q.mp hx hy' t, pow_mul, fx, fy, one_pow, one_mul,
    sum_const, card_range, nsmul_eq_mul] at test
  exact (mul_ne_zero hu (mul_ne_zero hu e)) test

end Fault.Lattice.Mask
