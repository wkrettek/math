import GridFault.Green
import GridFault.Parity.Expansion
import Mathlib.Tactic.LinearCombination

/-!
# Parity of a boundary slice
-/

noncomputable section

/- Taylor expansion at a root of the Dirichlet path polynomial. -/
namespace Fault.Arithmetic.Slice
open Q2 Finset

variable {R : Type*} [CommRing R] {x t w r : R} {n : ℕ}

def J (w : R) (n : ℕ) : ℕ → R
  | 0 => 0
  | 1 => w
  | j + 2 => w * ((2 * (j : R) + 3) * J w n (j + 1) + ((n : R)^2 - ((j : R) + 1)^2) * J w n j)

theorem J_step (w : R) (n j : ℕ) : J w n (j + 2) =
    w * ((2 * (j : R) + 3) * J w n (j + 1) + ((n : R)^2 - ((j : R) + 1)^2) * J w n j) := by rw [J]

theorem scaled (hit : P x n = 0) (symm : Q x n = 2 * r) (kt : x * t = 2) (ww : W t * w = 1)
    (j : ℕ) :
    (-4)^j * jval x n j = -(n : R) * r * 2^j * t^(j + 1) * J w n j := by
  induction j using twoStep with
  | z => simp [J, hit]
  | s =>
    have e := ode_mul (u := jval x n 1) (a := 0) (b := 2 * (n : R) * r) kt ww (by
      rw [jval_one, hit, symm]; ring)
    rw [pow_one, e, J]
    ring
  | h j a b =>
    have e := ode_mul (u := jval x n (j + 2)) (a := -(2 * (j : R) + 3) * jval x n (j + 1))
      (b := ((n : R)^2 - ((j : R) + 1)^2) * jval x n j) kt ww (by rw [jval_ode]; ring)
    calc
      _ = (-4)^(j + 1) * (-4 * jval x n (j + 2)) := by rw [pow_succ _ (j + 1), mul_assoc]
      _ = 2 * t * w * (2 * (j : R) + 3) * ((-4)^(j + 1) * jval x n (j + 1)) +
          4 * t^2 * w * ((n : R)^2 - ((j : R) + 1)^2) * ((-4)^j * jval x n j) := by
        rw [e, pow_succ _ j]; ring
      _ = _ := by rw [a, b, J_step, pow_succ _ (j + 1), pow_succ t (j + 2)]; ring

variable [Algebra ℝ R]

def total (t w : R) (n d : ℕ) :=
  ∑ j ∈ range (n - 1), algebraMap ℝ R (γ (j + d)) * t^j * J w n (j + 1)

theorem shiftedP (hn : 0 < n) (hit : P x n = 0) (symm : Q x n = 2 * r)
    (kt : x * t = 2) (ww : W t * w = 1) :
    P (x - 4) n = -2 * (n : R) * r * t^2 * total t w n 0 := by
  rw [sub_eq_add_neg, shiftP, total]
  have h : range n = range (n - 1 + 1) := by rw [Nat.sub_add_cancel hn]
  rw [h, Finset.sum_range_succ']
  simp only [jval_zero, hit, mul_zero, zero_mul, add_zero]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  have a : algebraMap ℝ R (γ j) = 2^j * facI R (j + 1) := by
    rw [γ, div_eq_mul_inv, map_mul, map_pow, map_ofNat, facI]
  rw [mul_assoc, mul_comm (jval _ _ _), scaled hit symm kt ww, a]
  ring

theorem shiftedQ (hn : 0 < n) (hit : P x n = 0) (symm : Q x n = 2 * r)
    (kt : x * t = 2) (ww : W t * w = 1) :
    Q (x - 4) n = 2 * r * (1 + 2 * t^2 * ((n : R)^2 * total t w n 1)) := by
  rw [sub_eq_add_neg, shiftQ, symm, total]
  have h : range n = range (n - 1 + 1) := by rw [Nat.sub_add_cancel hn]
  rw [h, Finset.sum_range_succ']
  simp only [jval_zero, hit, mul_zero, zero_mul, add_zero]
  rw [← total, show 2 * r * (1 + 2 * t^2 * ((n : R)^2 * total t w n 1)) =
    2 * r + 4 * r * t^2 * (n : R)^2 * total t w n 1 by ring]
  apply congrArg (2 * r+·)
  rw [total, Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  have a : algebraMap ℝ R (γ (j + 1)) = 2^(j + 1) * facI R (j + 1 + 1) := by
    rw [γ, div_eq_mul_inv, map_mul, map_pow, map_ofNat, facI]
  rw [mul_assoc (facI _ _), mul_comm (jval _ _ _), scaled hit symm kt ww, a]
  ring

end Fault.Arithmetic.Slice

/- The ordinary path on the adjacent differences of a reflecting column. -/
namespace Fault.Arithmetic.Slice
open Q2 Finset

open Grid
variable {m : ℕ}

def spine (m : ℕ) : Op (m + 1) where
  toFun v i := 2 * v i - line true v i
  map_add' v w := by
    ext i
    change 2 * (v i + w i) - line true (fun j => v j + w j) i = (2 * v i - line true v i) + (2 * w i - line true w i)
    rw [line_add]; ring
  map_smul' a v := by
    ext i
    change 2 * (a * v i) - line true (fun j => a * v j) i = a * (2 * v i - line true v i)
    rw [line_mul']
    ring

abbrev Mat (m : ℕ) := Cen (spine m)
abbrev key (m : ℕ) := base (spine m)
abbrev tip (m : ℕ) := pulse (m + 1) 0

def deriv (m : ℕ) : Vec (m + 2) →ₗ[ℝ] Vec (m + 1) where
  toFun := diff
  map_add' := by intro v w; ext i; simp [diff]; ring
  map_smul' := by intro a v; ext i; simp [diff]; ring

theorem left_prev (i : Row m) : left i = prev i := by
  induction i using Fin.cases with
  | zero => rfl
  | succ i => rw [prev_succ]; rfl

theorem loop (v : Vec (m + 1)) (j : Row m) :
    act (Kp (m + 1)) v j = 2 * v j - line false v j := by
  change v (left j) + (if h : j.val + 1 < m + 1 then v ⟨j.val + 1, h⟩ else 1 * v j) = _
  rw [left_prev]
  simp only [line, Bool.false_eq_true, false_and, if_false, add_zero, next]
  split_ifs <;> first | omega | ring

theorem pass (v : Vec (m + 2)) :
    act (key m) (deriv m v) = deriv m (act (Kp (m + 2)) v) := by
  ext i
  change 2 * diff v i - line true (diff v) i = act _ _ i.castSucc - act _ _ i.succ
  rw [line_diff, loop, loop]
  unfold diff
  ring

theorem pass_P (j : ℕ) (v : Vec (m + 2)) :
    act (P (key m) j) (deriv m v) = deriv m (act (P (Kp (m + 2)) j) v) := by
  induction j using twoStep with
  | z => rw [P0, P0, act_zero, act_zero, map_zero]
  | s => rfl
  | h j a b => rw [P2, P2, act_sub, act_sub, act_mul, act_mul, b, a, pass, map_sub]

theorem first_deriv (m : ℕ) : deriv m (pulse (m + 2) 0) = tip m := by
  ext j
  change diff _ _ = _
  simp [diff, pulse]

theorem along (i : ℕ) (hi : i ≤ m + 1) :
    act (P (key m) (i + 1)) (tip m) = pulse (m + 1) i := by
  rw [← first_deriv m, pass_P, P_head _ _ (by omega)]
  ext j
  change diff _ _ = _
  simp only [diff, block, pulse, Fin.val_succ, Fin.coe_castSucc]
  split_ifs <;> first | omega | ring

theorem from_first {A B : Mat m} (h : act A (tip m) = act B (tip m)) : A = B := by
  apply Subtype.ext
  apply LinearMap.ext
  intro v
  rw [← sum_pulse v, map_sum, map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_smul, map_smul, ← along j.val j.isLt.le]
  change v j • act A _ = v j • act B _
  rw [act_comm A, act_comm B, h]

theorem vanishes (m : ℕ) : P (key m) (m + 2) = 0 := by
  apply from_first
  rw [along (m + 1) le_rfl, act_zero]
  ext j
  simp [pulse, (show j.val ≠ m + 1 by omega)]

end Fault.Arithmetic.Slice

/- Finite expansions in the reciprocal of half the Dirichlet path adjacency. -/
namespace Fault.Arithmetic.Slice
open Q2 Finset

structure Point {m : ℕ} (K : Op m) where
  t : Cen K
  twice : ∃ a, RC a ∧ t = 2 * a

variable {m : ℕ} {K : Op m} {f : Point K} {x y z : Cen K}

theorem Point.reg (f : Point K) : RC f.t := by
  obtain ⟨q, h, e⟩ := f.twice
  rw [e]
  exact (RC.lit 2).mul h

theorem Point.unit (f : Point K) (h : RC x) : IU (1 + f.t * x) := by
  obtain ⟨q, u, e⟩ := f.twice
  rw [e, mul_assoc]
  exact (u.mul h).unit

abbrev cs (a : ℝ) : Cen K := algebraMap ℝ (Cen K) a

inductive Series2 (f : Point K) : Cen K → Prop
| con {a : ℝ} : Regular 2 a → Series2 f (cs a)
| var : Series2 f f.t
| add {x y} : Series2 f x → Series2 f y → Series2 f (x + y)
| mul {x y} : Series2 f x → Series2 f y → Series2 f (x * y)
| inv {x y} : Series2 f x → RC y → (1 + f.t * x) * y = 1 → Series2 f y

namespace Series2

theorem reg (h : Series2 f x) : RC x := by
  induction h with
  | con a => exact RC.real a
  | var => exact f.reg
  | add _ _ a b => exact a.add b
  | mul _ _ a b => exact a.mul b
  | inv _ h _ _ => exact h

theorem zero (f : Point K) : Series2 f 0 := by
  simpa only [cs, map_zero] using con (f := f) (Regular.zero 2)

theorem one (f : Point K) : Series2 f 1 := by
  simpa only [cs, map_one] using con (f := f) (Regular.one 2)

theorem nat (f : Point K) (n : ℕ) : Series2 f n := by
  simpa only [cs, map_natCast] using con (f := f) (Regular.nat 2 n)

theorem lit (f : Point K) (n : ℕ) [n.AtLeastTwo] : Series2 f (OfNat.ofNat n) := by
  simpa only [Nat.cast_ofNat] using nat f (OfNat.ofNat n)

theorem neg (h : Series2 f x) : Series2 f (-x) := by
  simpa only [cs, map_neg, map_one, neg_one_mul] using
    (con (Regular.one 2).neg).mul h

theorem sub (h : Series2 f x) (k : Series2 f y) : Series2 f (x - y) := by
  rw [sub_eq_add_neg]
  exact h.add k.neg

theorem pow (h : Series2 f x) (n : ℕ) : Series2 f (x^n) := by
  induction n with
  | zero => rw [pow_zero]; exact one f
  | succ n a => rw [pow_succ]; exact a.mul h

theorem sum {ι : Type*} (s : Finset ι) {g : ι → Cen K}
    (h : ∀ i ∈ s, Series2 f (g i)) : Series2 f (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact zero _
  | @insert i s e ih =>
    rw [Finset.sum_insert e]
    exact (h i (by simp)).add (ih (fun j hj => h j (by simp [hj])))

theorem split (h : Series2 f x) :
    ∃ a : ℝ, ∃ u, Regular 2 a ∧ Series2 f u ∧ x = cs a + f.t * u := by
  induction h with
  | @con a h => exact ⟨a, 0, h, zero f, by simp⟩
  | var => exact ⟨0, 1, Regular.zero 2, one f, by simp [cs]⟩
  | add _ _ h k =>
    obtain ⟨a, u, ha, hu, e⟩ := h
    obtain ⟨b, v, hb, hv, d⟩ := k
    refine ⟨_, _, ha.add hb, hu.add hv, ?_⟩
    rw [e, d]; unfold cs; rw [map_add]; ring
  | @mul x y hx hy h k =>
    obtain ⟨a, u, ha, hu, e⟩ := h
    obtain ⟨b, v, hb, hv, d⟩ := k
    refine ⟨_, _, ha.mul hb, (hu.mul hy).add ((con ha).mul hv), ?_⟩
    rw [e, d]; unfold cs; rw [map_mul]; ring
  | @inv x y h b e _ =>
    refine ⟨_, _, Regular.one 2, (h.mul (inv h b e)).neg, ?_⟩
    unfold cs; rw [map_one]
    calc
      _ = (1 + f.t * x) * y + f.t*-(x * y) := by ring
      _ = _ := by rw [e]

theorem unit (h : Series2 f x) :
    ∃ y, Series2 f y ∧ (1 + f.t * x) * y = 1 := by
  obtain ⟨y, a, b⟩ := f.unit h.reg
  exact ⟨y, inv h a b, b⟩

end Series2

def Close (f : Point K) (d : ℕ) (x : Cen K) :=
  ∃ a b, Series2 f a ∧ Series2 f b ∧ x = 2 * a + f.t^d * b

namespace Close

variable {d : ℕ}

theorem even (h : Series2 f x) : Close f d (2 * x) :=
  ⟨x, 0, h, .zero _, by simp⟩

theorem high (h : Series2 f x) : Close f d (f.t^d * x) :=
  ⟨0, x, .zero _, h, by simp⟩

theorem add (h : Close f d x) (k : Close f d y) : Close f d (x + y) := by
  obtain ⟨u, v, a, b, e⟩ := h
  obtain ⟨c, l, g, j, p⟩ := k
  exact ⟨u + c, v + l, a.add g, b.add j, by rw [e, p]; ring⟩

theorem neg (h : Close f d x) : Close f d (-x) := by
  obtain ⟨u, v, a, b, e⟩ := h
  exact ⟨-u, -v, a.neg, b.neg, by rw [e]; ring⟩

theorem mul (h : Close f d x) (k : Series2 f y) : Close f d (x * y) := by
  obtain ⟨u, v, a, b, e⟩ := h
  exact ⟨u * y, v * y, a.mul k, b.mul k, by rw [e]; ring⟩

theorem down (h : Close f (d + 1) x) : Close f d x := by
  obtain ⟨u, v, a, b, e⟩ := h
  exact ⟨_, _, a, Series2.var.mul b, by rw [e, pow_succ]; ring⟩
end Close

end Fault.Arithmetic.Slice

/- Degree bounds over the rationals regular at two. Products add the allowed degrees. -/
namespace Fault.Arithmetic.Slice
open Q2 Finset

variable {R : Type*} [CommRing R] {z a b u v : R} {d k : ℕ}

inductive Poly (z : R) : ℕ → R → Prop
  | one : Poly z 0 1
  | var : Poly z 1 z
  | add {i x y} : Poly z i x → Poly z i y → Poly z i (x + y)
  | neg {i x} : Poly z i x → Poly z i (-x)
  | mul {i j x y} : Poly z i x → Poly z j y → Poly z (i + j) (x * y)
  | up {i j x} : Poly z i x → i ≤ j → Poly z j x

namespace Poly

theorem unit (z : R) (d : ℕ) : Poly z d 1 := one.up (Nat.zero_le _)

theorem sub (p : Poly z d a) (q : Poly z d b) : Poly z d (a - b) := by
  rw [sub_eq_add_neg]; exact p.add q.neg

theorem zero (z : R) (d : ℕ) : Poly z d 0 := by simpa using (unit z d).sub (unit z d)

theorem two (z : R) (d : ℕ) : Poly z d 2 := by
  rw [← one_add_one_eq_two]
  exact (unit z d).add (unit z d)

theorem read [Algebra ℝ R] (p : Poly z d a) (v : R →ₗ[ℝ] ℝ) (l : ∀ j, j ≤ d → Regular 2 (v (z^j))) :
    Regular 2 (v a) := by
  induction p generalizing v with
  | one => simpa using l 0 le_rfl
  | var => simpa using l 1 le_rfl
  | add _ _ i j => rw [map_add]; exact (i v l).add (j v l)
  | neg _ i => rw [map_neg]; exact (i v l).neg
  | up _ h i => exact i v (fun j b => l j (b.trans h))
  | @mul d k a b _ _ i j =>
    let f (x : R) := v.comp (LinearMap.mulLeft ℝ x)
    have s (h : ℕ) (a : h ≤ d) : Regular 2 (f (z^h) b) := by
      apply j
      intro r hr
      change Regular 2 (v (z^h * z^r))
      rw [← pow_add]
      exact l _ (Nat.add_le_add a hr)
    let g := v.comp (LinearMap.mulRight ℝ b)
    exact i g s
end Poly

def Fits (z : R) (d : ℕ) (a u : R) :=
  Poly z d u ∧ ∃ v, Poly z d v ∧ a = u + 2 * v

namespace Fits

theorem refl (p : Poly z d a) : Fits z d a a := ⟨p, 0, .zero _ _, by ring⟩

theorem one (z : R) : Fits z 0 1 1 := refl Poly.one

theorem zero (z : R) (d : ℕ) : Fits z d 0 0 := refl (Poly.zero _ _)

theorem up (p : Fits z d a u) (h : d ≤ k) : Fits z k a u := by
  obtain ⟨b, w, c, e⟩ := p
  exact ⟨b.up h, w, c.up h, e⟩

theorem sub (p : Fits z d a u) (q : Fits z d b v) : Fits z d (a - b) (u - v) := by
  obtain ⟨h, x, s, e⟩ := p
  obtain ⟨l, y, g, w⟩ := q
  exact ⟨h.sub l, _, s.sub g, by rw [e, w]; ring⟩

theorem swap (p : Fits z d a u) : Fits z d a (-u) := by
  obtain ⟨h, x, s, e⟩ := p
  exact ⟨h.neg, _, h.add s, by rw [e]; ring⟩

theorem mul (p : Fits z d a u) (q : Fits z k b v) : Fits z (d + k) (a * b) (u * v) := by
  obtain ⟨h, x, s, e⟩ := p
  obtain ⟨l, y, g, w⟩ := q
  exact ⟨h.mul l, _, ((h.mul g).add (s.mul l)).add ((s.mul g).add (s.mul g)),
    by rw [e, w]; ring⟩
end Fits

end Fault.Arithmetic.Slice

/- Doubling extracts the entire even cut index before reduction modulo two. -/
namespace Fault.Arithmetic.Slice
open Q2 Finset

variable {R : Type*} [CommRing R]

theorem concat (x : R) (a b : ℕ) :
    P x (a + b + 1) = P x (a + 1) * P x (b + 1) - P x a * P x b := by
  induction b using twoStep with
  | z => simp
  | s => rw [show a + 1 + 1 = a + 2 by omega, P2, P2 x 0]; simp; ring
  | h i u v =>
    rw [show a + (i + 2) + 1 = a + i + 1 + 2 by omega, P2,
      show a + i + 1 + 1 = a + (i + 1) + 1 by omega, v, u,
      show i + 2 + 1 = i + 1 + 2 by omega, P2 x (i + 1), P2 x i]
    ring

theorem twice (x : R) (u : ℕ) : P x (2 * u) = P x u * Q x u := by
  cases u with
  | zero => simp
  | succ u =>
    rw [show 2 * (u + 1) = u + (u + 1) + 1 by omega, concat, q_from_p, P2 x u]
    ring

def edge (z : R) := 2 * z - 4

def oddUnit (i : ℕ) (R : Type*) [Zero R] [One R] : R := if i % 2 = 1 then 1 else 0

theorem coarse (z : R) (i : ℕ) :
    Fits z (i - 1) (P (edge z) i) (oddUnit i R) := by
  induction i using twoStep with
  | z => exact Fits.zero z _
  | s => exact Fits.one z
  | h i a b =>
    have p : Fits z 1 (edge z) 0 := ⟨Poly.zero z _, _,
      Poly.var.sub (Poly.two z _), by unfold edge; ring⟩
    have u := ((p.mul b).up (show 1 + (i + 1 - 1) ≤ i + 2 - 1 by omega)).sub
      (a.up (by omega))
    rw [zero_mul, zero_sub] at u
    have q := u.swap
    rw [neg_neg, show oddUnit i R = oddUnit (i + 2) R by unfold oddUnit; split_ifs <;> first | rfl | omega] at q
    rw [P2]
    exact q

def reducedQ (z : R) (u : ℕ) := P (edge z) (u + 1) - (z - 2) * P (edge z) u

theorem normalizedQ (z : R) (u : ℕ) (hu : 0 < u) :
    Fits z u (reducedQ z u) (if u % 2 = 1 then z else 1) := by
  have v : Fits z 1 (z - 2) z := ⟨.var, _, (Poly.unit z 1).neg, by ring⟩
  have e := (coarse z (u + 1)).sub ((v.mul (coarse z u)).up (by omega))
  by_cases h : u % 2 = 1
  · have a : (u + 1) % 2 = 0 := by omega
    simpa [oddUnit, h, a, reducedQ] using e.swap
  · have a : (u + 1) % 2 = 1 := by omega
    simpa [oddUnit, h, a, reducedQ] using e

def lead (z : R) (i : ℕ) := if i % 2 = 1 then 1 else z

theorem cut (z : R) (i : ℕ) (hi : 0 < i) :
    ∃ (d : ℕ) (b : R), 0 < d ∧ Fits z (i - 1) b (lead z i) ∧ P (edge z) i = (d : R) * b := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    by_cases h : i % 2 = 1
    · exact ⟨1, _, by decide, by simpa [lead, h, oddUnit] using coarse z i, by simp⟩
    obtain ⟨u, rfl⟩ : ∃ u, i = 2 * u := ⟨i / 2, by omega⟩
    obtain ⟨d, b, hd, a, e⟩ := ih u (by omega) (by omega)
    have q : Q (edge z) u = 2 * reducedQ z u := by
      rw [q_from_p, reducedQ]
      unfold edge
      ring
    refine ⟨2 * d, b * reducedQ z u, by omega, ?_, ?_⟩
    · have r := (a.mul (normalizedQ z u (by omega))).up (show u - 1 + u ≤ 2 * u - 1 by omega)
      by_cases w : u % 2 = 1 <;> simpa [lead, h, w] using r
    · rw [twice, e, q]
      push_cast
      ring

end Fault.Arithmetic.Slice

/- The only terms of the transfer functions that can affect the odd-grid test. -/
namespace Fault.Arithmetic.Slice
open Q2 Finset

variable {m : ℕ} {K : Op m} {f : Point K} {x y z : Cen K}

variable {w : Cen K} {n : ℕ}

theorem Series2.Jreg (h : Series2 f w) (n j : ℕ) : Series2 f (J w n j) := by
  induction j using twoStep with
  | z => exact zero _
  | s => exact h
  | h j a b =>
    rw [J_step]
    exact h.mul (((((lit f 2).mul (nat f j)).add (lit f 3)).mul b).add
      ((((nat f n).pow 2).sub (((nat f j).add (one f)).pow 2)).mul a))

theorem tail (h : Series2 f w) (d a : ℕ) (b : a < n) :
    ∃ r, Series2 f r ∧ total f.t w n d =
      (∑ j ∈ range a, cs (γ (j + d)) * f.t^j * J w n (j + 1)) + f.t^a * r := by
  let F (j : ℕ) : Cen K := cs (γ (j + d)) * f.t^j * J w n (j + 1)
  let H (j : ℕ) : Cen K := cs (γ (a + j + d)) * f.t^j * J w n (a + j + 1)
  refine ⟨∑ j ∈ range (n - 1 - a), H j,
    Series2.sum _ (fun j _ => ((Series2.con (γ_reg _)).mul (Series2.var.pow j)).mul
      (h.Jreg _ _)), ?_⟩
  change ∑ j ∈ range (n - 1), F j = ∑ j ∈ range a, F j + _
  rw [show n - 1 = a + (n - 1 - a) by omega, Finset.sum_range_add, Finset.mul_sum, Nat.add_sub_cancel_left]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  simp only [F, H, pow_add]
  ring

theorem total_unit (h : Series2 f w) (ww : W f.t * w = 1) (hn : 1 < n) :
    Series2 f (total f.t w n 0) ∧ ∃ l, Series2 f l ∧ total f.t w n 0 * l = 1 := by
  obtain ⟨r, a, b⟩ := tail h 0 1 hn
  have e : total f.t w n 0 = 1 + f.t * (f.t * w + r) := by
    rw [b]
    norm_num [cs, J, γ]
    unfold W at ww
    linear_combination ww
  rw [e]
  have i := (Series2.var.mul h).add a
  exact ⟨(Series2.one f).add (Series2.var.mul i), i.unit⟩

theorem coeff01 (K : Op m) : (cs (K := K) (γ 0)) = 1 ∧ (cs (K := K) (γ 1)) = 1 := by
  norm_num [cs, γ, Nat.factorial]

theorem coeff2 (f : Point K) : ∃ a, Series2 f a ∧ (cs (K := K) (γ 2)) = 2 * a := by
  have g : Regular 2 ((1 : ℝ) / 3) := by
    simpa using (Regular.one 2).div_odd (r := 3) (by decide)
  refine ⟨_, .con g, ?_⟩
  unfold cs
  rw [show γ 2 = 2 * (1 / 3) by norm_num [γ, Nat.factorial], map_mul, map_ofNat]

theorem close_A (h : Series2 f w) (ww : W f.t * w = 1) (ho : n % 2 = 1) (hn : 2 < n) :
    Series2 f ((n : Cen K)^2 * total f.t w n 1) ∧
    Close f 2 ((n : Cen K)^2 * total f.t w n 1 - 1) := by
  obtain ⟨r, a, b⟩ := tail h 1 2 hn
  obtain ⟨u, g, l⟩ := coeff2 f
  have na := Series2.nat f n
  have t : Series2 f f.t := .var
  have i := h.Jreg n 2
  have e : total f.t w n 1 = w + 2 * u * f.t * J w n 2 + f.t^2 * r := by
    rw [b, Finset.sum_range_succ, Finset.sum_range_one, (coeff01 K).2, l]
    simp only [pow_zero, pow_one, mul_one, one_mul]
    rfl
  rw [e]
  constructor
  · exact (na.pow 2).mul ((h.add ((((Series2.lit f 2).mul g).mul t).mul i)).add
      ((t.pow 2).mul a))
  have eu : ∃ q, Series2 f q ∧ (n : Cen K)^2 - 1 = 2 * q := by
    refine ⟨_, Series2.nat f (n / 2 * (n + 1)), ?_⟩
    have q := congrArg (fun j : ℕ => (j : Cen K)) (show n = 2 * (n / 2) + 1 by omega)
    push_cast at q ⊢
    linear_combination ((n : Cen K) + 1) * q
  obtain ⟨q, o, s⟩ := eu
  refine ⟨_, _, o.add ((((na.pow 2).mul g).mul t).mul i),
    (na.pow 2).mul (h.add a), ?_⟩
  unfold W at ww
  linear_combination s + (n : Cen K)^2 * ww

end Fault.Arithmetic.Slice

/- Four consecutive terms suffice even when the cut has a large power of two. -/
namespace Fault.Arithmetic.Slice
open Q2 Finset

variable {m : ℕ} {K : Op m} {f : Point K} {x y z : Cen K}

variable {w l : Cen K} {n : ℕ}

theorem close_total (h : Series2 f w) (ww : W f.t * w = 1) (hn : 4 < n) :
    Close f 4 (total f.t w n 0 - (1 + f.t + f.t^2)) := by
  obtain ⟨r, a, b⟩ := tail h 0 4 hn
  obtain ⟨u, g, l⟩ := coeff2 f
  have t : Series2 f f.t := .var
  have gh : Series2 f (cs (γ 3)) := .con (γ_reg _)
  have e : total f.t w n 0 =
      w + f.t * (3 * w^2) + 2 * u * f.t^2 * J w n 3 +
      cs (γ 3) * f.t^3 * (w^3 * (105 * w + 10 * (n : Cen K)^2 - 55)) + f.t^4 * r := by
    rw [b]
    simp only [sum_range_succ, sum_range_zero, Nat.add_zero, (coeff01 K).1, (coeff01 K).2, l]
    norm_num [J]
    ring
  have aux : w - 1 = f.t^2 * w := by unfold W at ww; linear_combination ww
  have c₁ : w - 1 - f.t^2 = f.t^4 * w := by linear_combination (1 + f.t^2) * aux
  have c₂ : 3 * w^2 - 1 = 2 * (w^2 + f.t^2 * w) + f.t^4 * w^2 := by
    linear_combination (1 + w + f.t^2 * w) * aux
  have c₃ : 105 * w + 10 * (n : Cen K)^2 - 55 =
      2 * (25 + 5 * (n : Cen K)^2) + 105 * f.t^2 * w := by linear_combination 105 * aux
  have q := (Series2.nat f n).pow 2
  have z := (Series2.lit f 25).add ((Series2.lit f 5).mul q)
  refine ⟨_, _, ((t.mul ((h.pow 2).add ((t.pow 2).mul h))).add
    ((g.mul (t.pow 2)).mul (h.Jreg n 3))).add (((gh.mul (t.pow 3)).mul
    (h.pow 3)).mul z), ((h.add (t.mul (h.pow 2))).add
      ((((Series2.lit f 105).mul gh).mul t).mul (h.pow 4))).add a, ?_⟩
  rw [e, c₃]
  linear_combination c₁ + f.t * c₂

theorem close_inverse (h : Series2 f w) (ww : W f.t * w = 1) (hn : 4 < n)
    (hl : Series2 f l) (e : total f.t w n 0 * l = 1) :
    Close f 4 (l - (1 + f.t + f.t^3)) := by
  have t : Series2 f f.t := .var
  have a := Series2.one f
  have g := close_total h ww hn
  have b := g.mul ((a.add t).add (t.pow 3))
  have d : Close f 4 (2 * (f.t + f.t^2 + f.t^3) + f.t^4 * (1 + f.t)) :=
    (Close.even ((t.add (t.pow 2)).add (t.pow 3))).add (Close.high (a.add t))
  convert ((b.add d).neg.mul hl) using 1
  linear_combination (1 + f.t + f.t^3) * e

end Fault.Arithmetic.Slice

/- Sampling reciprocal powers without division by an unknown power of two. -/
namespace Fault.Arithmetic.Slice
open Q2 Finset

variable {m : ℕ} {K : Op m} {f : Point K} {x y z : Cen K}

variable {d k : ℕ}

structure Admits (f : Point K) (z : Cen K) (d : ℕ) (v : Cen K →ₗ[ℝ] ℝ) : Prop where
  head : ∀ j, j ≤ d → Regular 2 (v (z^j))
  tail : ∀ s, RC s → Regular 2 (v (f.t * s))

theorem Admits.read {v : Cen K →ₗ[ℝ] ℝ} (h : Admits f z d v)
    (zt : z * f.t = 1) (p : Poly z k x) (b : k ≤ d) (a : Series2 f y) :
    Regular 2 (v (x * y)) := by
  let L := v.comp (LinearMap.mulRight ℝ y)
  apply Poly.read p L
  intro j l
  change Regular 2 (v (z^j * y))
  have h0 (q : Cen K) (c : ℝ) (w : Regular 2 c) (u : Regular 2 (v q)) :
      Regular 2 (v (q * cs c)) := by
    rw [mul_comm q, cs, ← Algebra.smul_def, map_smul, smul_eq_mul]
    exact w.mul u
  induction j generalizing y with
  | zero =>
    obtain ⟨c, s, u, r, e⟩ := a.split
    rw [e, mul_add, map_add]
    apply (h0 _ _ u (h.head 0 (by omega))).add
    rw [pow_zero, one_mul]
    exact h.tail _ r.reg
  | succ j ih =>
    obtain ⟨c, s, u, r, e⟩ := a.split
    rw [e, mul_add, map_add]
    apply (h0 _ _ u (h.head _ (by omega))).add
    rw [pow_succ, mul_assoc, ← mul_assoc z, zt, one_mul]
    exact ih r (by omega)

structure Sample (f : Point K) (z : Cen K) (d : ℕ) where
  val : Cen K →ₗ[ℝ] ℝ
  reg : ∀ x, RC x → Regular 2 (val x)
  head : ∀ j, j ≤ d → Modulo 2 1 (val (z^j)) 1
  unit : z * f.t = 1

theorem tmul (v : Cen K →ₗ[ℝ] ℝ) (x : Cen K) : v (2 * x) = 2 * v x := by
  rw [show (2 : Cen K) = cs 2 by unfold cs; rw [map_ofNat], cs, ← Algebra.smul_def, map_smul, smul_eq_mul]

theorem Sample.admissible (v : Sample f z d) : Admits f z d v.val :=
  ⟨fun _ q => (v.head _ q).regular, fun _ u => v.reg _ (f.reg.mul u)⟩

theorem Sample.diff (v u : Sample f z d) : Admits f z d
    ((1 / 2 : ℝ) • (v.val - u.val)) := by
  refine ⟨?_, ?_⟩
  · intro j b
    obtain ⟨w, a, e⟩ := (v.head j b).sub (u.head j b)
    norm_num at e
    simp only [LinearMap.smul_apply, LinearMap.sub_apply, smul_eq_mul, e]
    simpa using a
  · intro s a
    obtain ⟨q, c, e⟩ := f.twice
    simp only [LinearMap.smul_apply, LinearMap.sub_apply, smul_eq_mul, e, mul_assoc, tmul]
    rw [show (1 : ℝ) / 2 * (2 * v.val (q * s) - 2 * u.val (q * s)) = v.val (q * s) - u.val (q * s) by ring]
    exact (v.reg _ (c.mul a)).sub (u.reg _ (c.mul a))

theorem Sample.read (v : Sample f z d) (p : Poly z k x) (b : k ≤ d) (a : Series2 f y) :
    Regular 2 (v.val (x * y)) := v.admissible.read v.unit p b a

theorem Sample.high (v : Sample f z d) (j : ℕ) (h : j < k) (e : RC x) :
    Modulo 2 1 (v.val (z^j * (f.t^k * x))) 0 := by
  obtain ⟨r, rfl⟩ : ∃ r, k = j + (r + 1) := ⟨k - j - 1, by omega⟩
  obtain ⟨q, a, l⟩ := f.twice
  rw [pow_add, ← mul_assoc, ← mul_assoc, ← mul_pow, v.unit, one_pow, one_mul,
    pow_succ', mul_assoc]
  have s := v.reg _ (a.mul ((f.reg.pow r).mul e))
  refine ⟨_, s, ?_⟩
  rw [l, mul_assoc, tmul]
  norm_num

theorem Sample.close (v : Sample f z d) {j : ℕ} (b : j ≤ d) (h : j < k)
    (e : Close f k x) : Modulo 2 1 (v.val (z^j * x)) 0 := by
  obtain ⟨a, c, u, l, rfl⟩ := e
  have p : Poly z j (z^j) := by
    clear b h
    induction j with
    | zero => rw [pow_zero]; exact Poly.one
    | succ j ih => rw [pow_succ]; exact ih.mul Poly.var
  have q := v.read p b u
  rw [mul_add, map_add, mul_left_comm, tmul]
  have t : Modulo 2 1 (2 * v.val (z^j * a)) 0 := ⟨_, q, by norm_num⟩
  exact t.add (v.high _ h l.reg)

end Fault.Arithmetic.Slice

/- The low powers in the Laurent expansion are the same at a row and its reflection. -/
namespace Fault.Arithmetic.Slice
open Q2 Finset

variable {m : ℕ} {K : Op m} {f : Point K} {x y z : Cen K}

variable {d : ℕ} {a l b : Cen K}

theorem Close.second (u : Close f 4 (l - (1 + f.t + f.t^3))) (h : Series2 f l)
    (v : Close f 2 (a - 1)) : Close f 2 (l * a - (1 + f.t)) := by
  have c : Close f 2 (f.t^2 * f.t) := Close.high Series2.var
  convert ((v.mul h).add u.down.down).add c using 1
  ring

theorem Sample.head0 (v : Sample f z d) : Modulo 2 1 (v.val 1) 1 := by
  simpa only [pow_zero] using v.head 0 (by omega)

theorem Sample.short (v : Sample f z d) (hd : 3 ≤ d)
    (h : Close f 2 (a - (1 + f.t))) :
    Modulo 2 1 (v.val a) 1 ∧ Modulo 2 1 (v.val (z * a)) 0 := by
  have e := v.close (j := 0) (by omega) (by decide) h
  have p := v.high 0 (k := 1) (by decide) RC.one
  simp only [pow_zero, pow_one, one_mul, mul_one] at e p
  have s := e.add (v.head0.add p)
  have g := v.close (j := 1) (by omega) (by decide) h
  have u := v.head 1 (by omega)
  simp only [pow_one] at u g
  have q := g.add (u.add v.head0)
  rw [← map_add, ← map_add, sub_add_cancel] at s
  rw [← map_add, ← map_add, mul_sub, mul_add, mul_one, v.unit, sub_add_cancel] at q
  exact ⟨s, q.changeInt (by decide)⟩

theorem Sample.long (v : Sample f z d) (hd : 3 ≤ d)
    (h : Close f 4 (l - (1 + f.t + f.t^3))) :
    Modulo 2 1 (v.val (z^2 * l)) 0 ∧ Modulo 2 1 (v.val (z^3 * l)) 1 := by
  have zt := v.unit
  have e := v.close (j := 2) (by omega) (by decide) h
  have g := v.close (j := 3) (by omega) (by decide) h
  have p := v.high 0 (k := 1) (by decide) RC.one
  have u := v.head 1 (by omega)
  simp only [pow_zero, pow_one, mul_one, one_mul] at p u
  have a := v.head 2 (by omega)
  have q := v.head 3 (by omega)
  have u₂ : z^2 * (1 + f.t + f.t^3) = z^2 + z + f.t := by
    linear_combination (z + f.t * (z * f.t + 1)) * zt
  have u₃ : z^3 * (1 + f.t + f.t^3) = z^3 + z^2 + 1 := by
    linear_combination (z^2 + (z * f.t)^2 + z * f.t + 1) * zt
  rw [mul_sub, u₂, map_sub, map_add, map_add] at e
  rw [mul_sub, u₃, map_sub, map_add, map_add] at g
  have h₁ := e.add ((a.add u).add p)
  have h₂ := g.add ((q.add a).add v.head0)
  rw [sub_add_cancel] at h₁ h₂
  exact ⟨h₁.changeInt (by decide), h₂.changeInt (by decide)⟩

end Fault.Arithmetic.Slice

/- A parity invariant for the two side currents after a common rescaling. -/
namespace Fault.Arithmetic.Slice
open Q2 Finset

variable {m : ℕ} {K : Op m} {f : Point K} {x y z : Cen K}

variable {d k i : ℕ} {a l b : Cen K}

theorem Poly.powers {R : Type*} [CommRing R] (z : R) (j : ℕ) : Poly z j (z^j) := by
  induction j with
  | zero => rw [pow_zero]; exact Poly.one
  | succ j ih => rw [pow_succ]; exact ih.mul Poly.var

theorem Fits.read (v : Sample f z d) (h : Fits z k x b)
    (j : ℕ) (lo : k + j ≤ d) (a : Series2 f l) {r : ℤ}
    (e : Modulo 2 1 (v.val (b * z^j * l)) r) :
    Modulo 2 1 (v.val (x * z^j * l)) r := by
  obtain ⟨_, w, p, rfl⟩ := h
  have t := v.read (p.mul (Poly.powers z j)) lo a
  have q : Modulo 2 1 (2 * v.val (w * z^j * l)) 0 := ⟨_, t, by norm_num⟩
  rw [add_mul, add_mul, mul_assoc 2 w, mul_assoc 2, map_add, tmul]
  simpa using e.add q

theorem Fits.poly (h : Fits z k x b) : Poly z k x := by
  obtain ⟨a, w, p, rfl⟩ := h
  rw [two_mul]
  exact a.add (p.add p)

theorem parity (v u : Sample f z d) (hd : 3 ≤ d) (s : Fits z k b (lead z i)) (lo : k + 2 ≤ d)
    (p : Series2 f l) (q : Series2 f a)
    (cl : Close f 4 (l - (1 + f.t + f.t^3))) (ca : Close f 2 (a - (1 + f.t))) :
    Modulo 2 1 (v.val (b * z^2 * l) - u.val (b * a)) 1 := by
  have ⟨e, g⟩ := v.long hd cl
  have ⟨r, t⟩ := u.short hd ca
  have w : b * a = b * z^0 * a := by simp
  rw [w]
  unfold lead at s
  split at s
  · exact ((s.read v 2 lo p (r := 0) (by simpa using e)).sub
      (s.read u 0 (by omega) q (r := 1) (by simpa using r))).changeInt (by decide)
  · rw [show z^3 = z * z^2 by ring] at g
    exact ((s.read v 2 lo p g).sub
      (s.read u 0 (by omega) q (r := 0) (by simpa using t))).changeInt (by decide)

def Bright (r s t : ℝ) :=
  Regular 2 r ∧ Regular 2 s ∧ Regular 2 t ∧ Modulo 2 1 (r + s) 1

theorem half_fields {r s t h w : ℝ} (hr : Regular 2 r)
    (hs : Regular 2 ((1 / 2) * (r - s))) (ht : Regular 2 t) (hh : Regular 2 h) (hw : Regular 2 w)
    (e : Modulo 2 1 (r - h) 1) :
    Bright ((r + s) / 2 + t) ((r - s) / 2 + t - h) (2 * r + 3 * t - w) ∧
    Bright ((r + s) / 2 + t) ((r - s) / 2 + t - h) (w - t) := by
  have a : Regular 2 ((r + s) / 2 + t) := by
    rw [show (r + s) / 2 + t = r - 1 / 2 * (r - s) + t by ring]
    exact (hr.sub hs).add ht
  have c : Regular 2 ((r - s) / 2 + t - h) := by
    rw [show (r - s) / 2 = 1 / 2 * (r - s) by ring]
    exact (hs.add ht).sub hh
  have d : Modulo 2 1 ((r + s) / 2 + t + ((r - s) / 2 + t - h)) 1 := by
    obtain ⟨u, z, l⟩ := e
    refine ⟨_, z.add ht, ?_⟩
    norm_num at l ⊢
    linarith
  have g : Regular 2 (2 * r + 3 * t - w) := by
    simpa using (((Regular.nat 2 2).mul hr).add ((Regular.nat 2 3).mul ht)).sub hw
  exact ⟨⟨a, c, g, d⟩, ⟨a, c, hw.sub ht, d⟩⟩

/- Parity for both orientations. The two reflected readings need one less row of clearance. -/

def readAt (v : Sample f z d) (b m : Cen K) : ℝ := v.val (b * z^2 * m)

def readNext (v : Sample f z d) (b m : Cen K) : ℝ := v.val (b * z^3 * m)

def beam (v u : Sample f z d) (b l m : Cen K) :=
  (readAt v b m + readAt u b l) / 2

def across (v u : Sample f z d) (b m : Cen K) :=
  (readAt v b m - readAt u b m) / 2

def moved (v : Sample f z d) (b l m : Cen K) :=
  (3 * readAt v b m + readAt v b l) / 2 - readNext v b m

def other (v : Sample f z d) (b l m : Cen K) :=
  readNext v b m - (readAt v b m - readAt v b l) / 2

theorem shift_read (v : Sample f z d) (b l a : Cen K) :
    readAt v b (l + 2 * f.t^2 * a) = readAt v b l + 2 * v.val (b * a) := by
  unfold readAt
  have h := v.unit
  rw [show b * z^2 * (l + 2 * f.t^2 * a) = b * z^2 * l + 2 * (b * a) * (z * f.t)^2 by ring,
    h, one_pow, mul_one, map_add, tmul]

theorem signals (v u : Sample f z d) (hd : 3 ≤ d) (s : Fits z k b (lead z i)) (lo : k + 2 ≤ d)
    (p : Series2 f l) (q : Series2 f a)
    (cl : Close f 4 (l - (1 + f.t + f.t^3))) (ca : Close f 2 (a - (1 + f.t)))
    (extra : Modulo 2 1 (v.val (z^(k + 3))) 1) :
    let m := l + 2 * f.t^2 * a
    Bright (beam v u b l m) (across v u b m) (moved v b l m) ∧
    Bright (beam v u b l m) (across v u b m) (other v b l m) := by
  let m₀ := l + 2 * f.t^2 * a
  have pm : Series2 f m₀ := p.add (((Series2.lit f 2).mul (Series2.var.pow 2)).mul q)
  have v₁ : Admits f z (k + 3) v.val := by
    refine ⟨fun j e => ?_, v.admissible.tail⟩
    rcases e.eq_or_lt with rfl|h
    · exact extra.regular
    exact (v.head _ (by omega)).regular
  have r := v.read (s.poly.mul (Poly.powers z 2)) lo p
  have j : Regular 2 (1 / 2 * (readAt v b l - readAt u b l)) :=
    (v.diff u).read v.unit (s.poly.mul (Poly.powers z 2)) lo p
  have h := half_fields r j (v.read s.poly (by omega) q) (u.read s.poly (by omega) q)
    (v₁.read v.unit (s.poly.mul (Poly.powers z 3)) le_rfl pm) (parity v u hd s lo p q cl ca)
  change Bright ((readAt v b l + readAt u b l) / 2 + v.val (b * a))
      ((readAt v b l - readAt u b l) / 2 + v.val (b * a) - u.val (b * a))
      (2 * readAt v b l + 3 * v.val (b * a) - readNext v b m₀) ∧
    Bright _ _ (readNext v b m₀ - v.val (b * a)) at h
  dsimp only [beam, across, moved, other]
  rw [shift_read, shift_read]
  dsimp only [m₀, readAt] at h ⊢
  convert h using 2 <;> ring

end Fault.Arithmetic.Slice

/- The constant frequency was removed by taking adjacent differences. Every remaining frequency is a
unit at two. -/
namespace Fault.Arithmetic.Slice
open Q2 Finset

open Grid
variable {m : ℕ}

def turn (m : ℕ) : Mat m := -P (key m) (m + 1)
def halfKey (m : ℕ) : Mat m := half _ * key m

theorem turns (m : ℕ) : Q (key m) (m + 2) = 2 * turn m := by
  have h := p_prev (key m) (m + 1)
  rw [vanishes, mul_zero] at h
  unfold turn
  linear_combination h

theorem turn_sq (m : ℕ) : (turn m)^2 = 1 := by
  have h := pell (key m) (m + 2)
  rw [turns, vanishes] at h
  have a : (2 : Mat m) * half (Mat m) = 1 := half_eq
  calc
    _ = (2 * half (Mat m))^2 * (turn m)^2 := by rw [a, one_pow, one_mul]
    _ = (2 * half (Mat m))^2 := by linear_combination (half (Mat m))^2 * h
    _ = 1 := by rw [a, one_pow]

theorem double_key (m : ℕ) : 2 * halfKey m = key m := by
  rw [halfKey, ← mul_assoc, half_eq, one_mul]

theorem key_reg (m : ℕ) : RC (key m) := by
  intro v a i
  change Regular 2 (2 * v i - line true v i)
  apply (regular2.mul (a i)).sub
  unfold line
  refine (((a i).sub (a _)).add ((a i).sub (a _)) |>.add ?_).add ?_ <;>
    split <;> first | apply a | exact Regular.zero _

theorem inverse_path (h : (m + 2) % 2 = 1) : IU (key m) := by
  have e (k : ℕ) : ∃ x, RC x ∧ key m * x = 1 - (-1 : Mat m)^k * P (key m) (2 * k + 1) := by
    induction k with
    | zero => exact ⟨0, RC.zero, by simp⟩
    | succ k ih =>
      obtain ⟨x, a, b⟩ := ih
      have c := key_reg m
      refine ⟨_, a.add ((RC.one.neg.pow k).mul (c.chebP (2 * k + 2))), ?_⟩
      rw [show 2 * (k + 1) + 1 = 2 * k + 1 + 2 by omega, P2 _ (2 * k + 1), pow_succ, mul_add, b]
      ring
  obtain ⟨x, a, b⟩ := e ((m + 2) / 2)
  rw [show 2 * ((m + 2) / 2) + 1 = m + 2 by omega, vanishes, mul_zero, sub_zero] at b
  exact ⟨x, a, b⟩

structure Window (m : ℕ) where
  f : Point (spine m)
  unit : key m * f.t = 2
  w : Mat m
  series : Series2 f w
  eq : W f.t * w = 1

theorem window (h : (m + 2) % 2 = 1) : Nonempty (Window m) := by
  obtain ⟨x, a, b⟩ := inverse_path h
  let f : Point (spine m) := ⟨2 * x, x, a, rfl⟩
  obtain ⟨w, q, e⟩ := (Series2.var (f := f)).neg.unit
  refine ⟨⟨f, ?_, w, q, ?_⟩⟩
  · change key m * (2 * x) = 2
    rw [mul_left_comm, b, mul_one]
  · rw [show W f.t = 1 + f.t * (-f.t) by unfold W; ring, e]

theorem Window.zt (s : Window m) : halfKey m * s.f.t = 1 := by
  rw [halfKey, mul_assoc, s.unit, mul_comm, half_eq]

end Fault.Arithmetic.Slice
