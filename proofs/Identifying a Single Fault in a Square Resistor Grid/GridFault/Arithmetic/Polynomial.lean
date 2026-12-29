import GridFault.Local.Extension

/-!
# Polynomial arithmetic for finite-field certificates
-/

noncomputable section

/- Polynomial operations on coefficient lists for the order and trace tests. -/
namespace Fault.Lattice.Mask
open Arithmetic Arithmetic.Q2 Deep

abbrev Vec := List ℤ

def ev {R : Type} [CommRing R] (z : R) : Vec → R
| [] => 0
| a::u => a + z * ev z u

def add : Vec → Vec → Vec
| [], v => v
| u, [] => u
| a::u, b::v => (a + b)::add u v

def mul (v : Vec) : Vec → Vec
| [] => []
| a::u => add (v.map (a*·)) (0::mul v u)

def modP (u : Vec) := u.map (·%257)

def term : ℕ → Vec × Vec
| 0 => ([2], [2, 1])
| k + 1 =>
  let (a, b) := term k
  (b, add (add (b.map (2*·)) (0::b)) (a.map (-·)))

def reflect : Vec → Vec
| [] => []
| [a] => [a]
| a::b::u => a::(-b)::reflect u

def carry := add (add (term 257).1 (reflect (term 257).1)) [-4]

def lift2 : Vec → Vec
| [] => []
| [a] => [a]
| a::b::u => a::0::lift2 (b::u)

def product : List Vec → Vec
| [] => [1]
| a::u => mul a (product u)

variable {R : Type} [CommRing R] (z : R)

theorem ev_add (a b : Vec) : ev z (add a b) = ev z a + ev z b := by
  induction a generalizing b with
  | nil => simp [ev, add]
  | cons a l ih =>
    cases b with
    | nil => simp [ev, add]
    | cons b r => rw [add, ev, ev, ev, ih, Int.cast_add]; ring

theorem ev_scale (c : ℤ) (a : Vec) : ev z (a.map (c*·)) = c * ev z a := by
  induction a with
  | nil => simp [ev]
  | cons a l ih => rw [List.map_cons, ev, ev, ih, Int.cast_mul]; ring

theorem ev_mul (a b : Vec) : ev z (mul a b) = ev z a * ev z b := by
  induction b with
  | nil => simp [ev, mul]
  | cons b l ih => rw [mul, ev_add, ev_scale, ev, ev, ih, Int.cast_zero]; ring

theorem ev_term (i : ℕ) :
    ev z (term i).1 = Q (2 + z) i ∧ ev z (term i).2 = Q (2 + z) (i + 1) := by
  induction i with
  | zero => simp [term, ev]
  | succ i ih =>
    rw [term]
    simp only [ev_add, ev_scale, ev, Int.cast_zero, Int.cast_ofNat, zero_add, ih.2]
    refine ⟨trivial, ?_⟩
    have v : ((term i).1.map (-·)) = (term i).1.map ((-1 : ℤ)*·) := by simp
    rw [v, ev_scale, ih.1, Int.cast_neg, Int.cast_one, Q2step]
    ring

theorem ev_reflect (a : Vec) : ev z (reflect a) = ev (-z) a := by
  induction a using reflect.induct with
  | case1 => rfl
  | case2 a => simp [ev, reflect]
  | case3 a b u ih => rw [reflect, ev, ev, ev, ev, ih, Int.cast_neg]; ring

theorem ev_lift (a : Vec) : ev z (lift2 a) = ev (z^2) a := by
  induction a using lift2.induct with
  | case1 => rfl
  | case2 a => simp [ev, lift2]
  | case3 a b u ih => rw [lift2, ev, ev, ih, Int.cast_zero]; simp only [ev]; ring

theorem ev_carry [Fact (Nat.Prime 257)] :
    ev z carry = 257 * substZ (2 + z) (digit 257) := by
  unfold carry
  rw [ev_add, ev_add, ev_reflect, (ev_term z 257).1, (ev_term (-z) 257).1,
    show 2+ -z = 4 - (2 + z) by ring]
  simpa [ev, sub_eq_add_neg] using digit_spec (p := 257) (2 + z)

end Fault.Lattice.Mask
