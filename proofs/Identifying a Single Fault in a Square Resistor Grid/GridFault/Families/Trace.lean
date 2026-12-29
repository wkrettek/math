import GridFault.Arithmetic.Polynomial
import Lean.Elab.Term

/-!
# One trace calculation for orders 3, 5 and 17

Write tr(a) = a + a⁻¹. Elimination gives T · tr(a) = R, allowing T = 0.
On homogeneous coordinates (R,T), take the third power, the fifth power,
then square eight times. If a^3840 = 1 the result must represent 2.
The polynomial identity checked below contradicts this for every nontrivial
new root. Coefficients use increasing order of degree.
-/

namespace Fault.Lattice.Uniform
open Mask

abbrev Pair := Vec × Vec

def powX (i : ℕ) : Vec := List.replicate i 0 ++ [1]
def traceV (l i : ℕ) := add (powX (i % l)) (powX (l - i % l))
def diff (a b : Vec) := add a (b.map ((-1 : ℤ)*·))
def plus (s : Bool) (a b : Vec) := if s then add a b else diff a b

def fold (l : ℕ) : Vec → ℕ → Vec
| [], _ => []
| a::u, i => add ((powX (i % l)).map (a*·)) (fold l u (i + 1))

def prod (l : ℕ) (a b : Vec) := (fold l (mul a b) 0).map (· % 119297)

def start (l : ℕ) (s : Bool) (k : ℕ) : Pair :=
  let a := traceV l k
  let b := traceV l 1
  (diff (plus s [8] (prod l a b)) (prod l b b), plus s a b)

def triple (l : ℕ) (q : Pair) : Pair :=
  let (a, b) := q
  let t := prod l b b
  (prod l a (diff (prod l a a) (t.map (3*·))), prod l t b)

def quint (l : ℕ) (q : Pair) : Pair :=
  let (a, b) := q
  let r := prod l a a
  let t := prod l b b
  let t2 := prod l t t
  (prod l a (add (prod l r r) ((diff t2 (prod l r t)).map (5*·))), prod l t2 b)

def doubleN (l : ℕ) (q : Pair) : ℕ → Pair
  | 0 => q
  | n + 1 =>
    let (a, b) := doubleN l q n
    let t := prod l b b
    (diff (prod l a a) (add t t), t)

def obstruction (l : ℕ) (s : Bool) (k : ℕ) :=
  let (a, b) := doubleN l (quint l (triple l (start l s k))) 8
  diff a (add b b)

def check (l : ℕ) (s : Bool) (k : ℕ) (w : Vec) :=
  (diff (prod l (obstruction l s k) w) [-1, 1]).all fun x => x % 119297 == 0

variable {l : ℕ} {K : Type} [Field K] {z a b : K}

theorem ev_X (i : ℕ) : ev z (powX i) = z^i := by
  induction i with
  | zero => simp [powX, ev]
  | succ i ih =>
    change ev z (0 :: powX i) = _
    rw [ev, Int.cast_zero, zero_add, ih, pow_succ']

theorem ev_diff (v w : Vec) : ev z (diff v w) = ev z v - ev z w := by
  rw [diff, ev_add, ev_scale, Int.cast_neg, Int.cast_one]; ring

theorem power_mod (h : z^l = 1) (i : ℕ) : z^(i % l) = z^i := by
  calc
    _ = z^(i % l + l * (i / l)) := by rw [pow_add, pow_mul, h, one_pow, mul_one]
    _ = _ := by rw [Nat.mod_add_div]

theorem ev_fold (h : z^l = 1) (v : Vec) (i : ℕ) : ev z (fold l v i) = z^i * ev z v := by
  induction v generalizing i with
  | nil => simp [fold, ev]
  | cons x v ih =>
    rw [fold, ev_add, ev_scale, ev_X, power_mod h, ih, ev, pow_succ]
    ring

theorem ev_trace (h : z^l = 1) (hl : 0 < l) (i : ℕ) : ev z (traceV l i) = omegaPair (z^i) := by
  rw [traceV, ev_add, ev_X, ev_X, omegaPair]
  have e : z^(l - i % l) = (z^(i % l))⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    rw [← pow_add, Nat.sub_add_cancel (Nat.mod_lt i hl).le, h]
  rw [e, power_mod h]

def pm (s : Bool) (a b : K) := if s then a + b else a - b
def rn (s : Bool) (a b : K) := pm s 8 (a * b) - b * b

theorem ev_pm (z : K) (s : Bool) (v w : Vec) :
    ev z (plus s v w) = pm s (ev z v) (ev z w) := by
  cases s <;> simp [plus, pm, ev_add, ev_diff]

variable [CharP K 119297]

theorem ev_prod (h : z^l = 1) (v w : Vec) : ev z (prod l v w) = ev z v * ev z w := by
  have r (q : Vec) : ev z (q.map (· % 119297)) = ev z q := by
    induction q with
    | nil => rfl
    | cons x q ih =>
      have t : ((x % 119297 : ℤ) : K) = x := by
        rw [← sub_eq_zero, ← Int.cast_sub, CharP.intCast_eq_zero_iff K 119297]
        refine ⟨-(x / 119297), ?_⟩
        rw [Int.emod_def]
        ring
      rw [List.map_cons, ev, ev, ih, t]
  rw [prod, r, ev_fold h, pow_zero, one_mul, ev_mul]

theorem sound (h : z^l = 1) (nz : z ≠ 1) {s : Bool} {k : ℕ} {w : Vec}
    (g : check l s k w = true) : ev z (obstruction l s k) ≠ 0 := by
  have r (v : Vec) (t : (v.all fun x => x % 119297 == 0) = true) : ev z v = 0 := by
    induction v with
    | nil => rfl
    | cons x v ih =>
      simp only [List.all_cons, Bool.and_eq_true, beq_iff_eq] at t
      rw [ev, ih t.2, mul_zero, add_zero]
      exact (CharP.intCast_eq_zero_iff K 119297 _).mpr (Int.dvd_of_emod_eq_zero t.1)
  intro p
  have u := r _ g
  rw [ev_diff, ev_prod h, p, zero_mul, zero_sub, neg_eq_zero] at u
  simp only [ev, Int.cast_neg, Int.cast_one, mul_zero, add_zero, mul_one] at u
  exact nz (by linear_combination u)

/-- A pair (R,T) represents a trace if R = T · (a + 1/a). No division by T. -/
def Represents (z a : K) (q : Pair) := ev z q.1 = ev z q.2 * omegaPair a

omit [CharP K 119297] in
theorem Represents.out {q : Pair} (t : Represents z a q) : ev z q.1 = ev z q.2 * omegaPair a := t

theorem Represents.cube {q : Pair} (t : Represents z a q) (h : z^l = 1) (ha : a ≠ 0) :
    Represents z (a^3) (triple l q) := by
  simp only [Represents, triple, ev_prod h, ev_diff, ev_scale, Int.cast_ofNat, t.out]
  unfold omegaPair
  field_simp
  ring

theorem Represents.five {q : Pair} (t : Represents z a q) (h : z^l = 1) (ha : a ≠ 0) :
    Represents z (a^5) (quint l q) := by
  simp only [Represents, quint, ev_prod h, ev_add, ev_diff, ev_scale, Int.cast_ofNat, t.out]
  have e : omegaPair (a^5) =
      omegaPair a ^ 5 - 5 * omegaPair a ^ 3 + 5 * omegaPair a := by
    unfold omegaPair
    field_simp
    ring
  rw [e]
  ring

theorem Represents.twice {q : Pair} (t : Represents z a q) (h : z^l = 1) (ha : a ≠ 0) (m : ℕ) :
    Represents z (a^(2^m)) (doubleN l q m) := by
  induction m with
  | zero => simpa [doubleN] using t
  | succ m ih =>
    rw [pow_succ, pow_mul, doubleN]
    simp only [Represents, ev_prod h, ev_diff, ev_add, ih.out]
    have nz := pow_ne_zero (2^m) ha
    generalize a ^ (2^m) = v at *
    unfold omegaPair
    field_simp
    ring

theorem zero (h : z^l = 1) (hl : 0 < l) (ha : a^3840 = 1) (s : Bool) (k : ℕ)
    (t : omegaPair a * pm s (omegaPair (z^k)) (omegaPair z) =
      rn s (omegaPair (z^k)) (omegaPair z)) :
    ev z (obstruction l s k) = 0 := by
  have n := power_unit (by decide) ha
  have b : Represents z a (start l s k) := by
    simp only [Represents, start, ev_diff, ev_pm, ev_prod h, ev_trace h hl, pow_one, ev,
      Int.cast_ofNat, mul_zero, add_zero]
    rw [mul_comm _ (omegaPair a)]; exact t.symm
  have v := ((b.cube h n).five h (pow_ne_zero _ n)).twice h (pow_ne_zero _ (pow_ne_zero _ n)) 8
  rw [← pow_mul, ← pow_mul, show 3 * (5 * 2^8) = 3840 by decide, ha] at v
  simp only [obstruction, ev_diff, ev_add, v.out, omegaPair, inv_one]
  ring

/- A proposal W for the identity obstruction · W = X - 1 in the group ring.
Each root in the calculation lies in the field of size 119297^8. Only the
checked multiplication below is used in the proof. -/
private def inverse (l : ℕ) (s : Bool) (k : ℕ) : Vec := Id.run do
  let mut r := [-1, 1]
  let mut x := obstruction l s k
  let n := 119297^8 - 2
  for i in [:n.log2 + 1] do
    if n.testBit i then r := prod l r x
    x := prod l x x
  return r

open Lean in
elab "inverse_list " n:num : term => do
  let l := n.getNat
  return toExpr <| (List.range (l / 2 + 1)).map fun k => (inverse l true k, inverse l false k)

private def witness (l : ℕ) (s : Bool) (k : ℕ) : Vec :=
  let table : List Pair := match l with
    | 3 => inverse_list 3
    | 5 => inverse_list 5
    | 17 => inverse_list 17
    | _ => []
  let v := table.getD k ([], [])
  if s then v.1 else v.2

set_option maxRecDepth 50000
set_option maxHeartbeats 50000000

theorem certified {l k : ℕ} (s : Bool) (L : l = 3 ∨ l = 5 ∨ l = 17) (h : k ≤ l / 2) :
    ∃ w, check l s k w = true := by
  refine ⟨witness l s k, ?_⟩
  rcases L with rfl|rfl|rfl <;> cases s <;> norm_num at h <;> interval_cases k <;> decide +kernel

end Fault.Lattice.Uniform
