import GridFault.Arithmetic.Transfer
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

/-!
# Passing from a base square to its odd multiples
-/

noncomputable section

/- Reflect a horizontal current across the sides. The cut on the mirror itself has zero current. -/
namespace Fault.Lattice

open Arithmetic Finset

open Grid

variable {m : ℕ} {x y : ℝ}

def body (f : Field m (m + 1)) (x y : ℝ) : Tile ℝ := fun i j =>
  if i = 0 then 0 else sample (blend f (-x) y) (i - 1) j

def lifted (f : Field m (m + 1)) (x y : ℝ) : Tile ℝ :=
  repeatTile (m + 2) x y (body f x y)

variable (f : Field m (m + 1))

theorem lifted_wave (x y) : Waves (m + 2) x y (lifted f x y) :=
  repeat_waves (by omega) _ _ _

theorem lifted_zero (x y j) : lifted f x y 0 j = 0 := by
  simp [lifted, body, repeatTile]

theorem lifted_last (x y j) : lifted f x y (m + 2) j = 0 := by
  have e := (lifted_wave f x y).shiftX 0 j
  simpa only [Nat.zero_add, lifted_zero, mul_zero] using e

theorem lifted_entry (x y) {i j} (a : i ≤ m) (b : j ≤ m + 1) :
    lifted f x y (i + 1) j = blend f (-x) y (ix m i) (ix (m + 1) j) := by
  unfold lifted
  rw [repeat_at _ _ _ (by omega) (by omega)]
  simp [body, sample]

theorem lifted_ix (x y) (i : Row m) (j : Axis m) :
    lifted f x y (i.val + 1) j.val = blend f (-x) y i j := by
  rw [lifted_entry _ _ _ (by omega) (by omega), ix_fin, ix_fin]

theorem lifted_left (x y) (i : Row m) (j : Axis m) :
    lifted f x y i.val j.val = if i = 0 then 0 else blend f (-x) y (prev i) j := by
  induction i using Fin.cases with
  | zero => simp [lifted_zero]
  | succ i =>
    rw [if_neg (Fin.succ_ne_zero _), prev_succ]
    exact lifted_ix f x y i.castSucc j

theorem lifted_right (x y) (i : Row m) (j : Axis m) :
    lifted f x y (i.val + 2) j.val =
      if i = Fin.last m then 0 else blend f (-x) y (next i) j := by
  induction i using Fin.lastCases with
  | last => simp [lifted_last]
  | cast i =>
    rw [if_neg (Fin.castSucc_ne_last _), next_cast]
    exact lifted_ix f x y i.succ j

theorem lifted_above (x y) (i : Row m) (j : Axis m) :
    lifted f x y (i.val + 1) (j.val - 1) = blend f (-x) y i (prev j) := by
  rw [lifted_entry _ _ _ (by omega) (by omega), ix_fin, ← ix_prev (show j.val ≤ m + 1 by omega), ix_fin]

theorem lifted_below (s : Signs x y) (i : Row m) (j : Axis m) :
    lifted f x y (i.val + 1) (j.val + 1) = blend f (-x) y i (next j) := by
  induction j using Fin.lastCases with
  | last =>
    have e := (lifted_wave f x y).shiftY (i.val + 1) 0
    rw [Nat.zero_add] at e
    rw [next_last, Fin.val_last, e, ← Fin.rev_zero, blend_y _ _ s.y2]
    exact congrArg (fun a => y * a) (lifted_ix f x y i 0)
  | cast j =>
    rw [next_cast]
    exact lifted_ix f x y i j.succ

def interior (f : Tile ℝ) (i j : ℕ) :=
  4 * f (i + 1) j - f i j - f (i + 2) j - f (i + 1) (j - 1) - f (i + 1) (j + 1)

theorem lifted_interior (s : Signs x y) (i : Row m) (j : Axis m) :
    interior (lifted f x y) i.val j.val = rect false (blend f (-x) y) i j := by
  rw [interior, lifted_ix, lifted_left, lifted_right, lifted_above, lifted_below _ s]
  simp only [rect, line, true_and, Bool.false_eq_true, false_and, if_false]
  split_ifs with c b q
  · rw [show prev i = i by rw [c, prev_zero], show next i = i by rw [b, next_last]]
    ring
  · rw [c, prev_zero]; ring
  · rw [q, next_last]; ring
  · ring

end Fault.Lattice

/- The reflected Green solution has just the stated source terms, including the seams. -/
namespace Fault.Lattice

open Arithmetic Finset

open Grid
variable {m : ℕ} {f : Field m (m + 1)} {x y : ℝ}

private theorem reflected_mass (g : Green f) (x y : ℝ) (i : Row m) (j : Axis m) :
    rect false (blend f (-x) y) i j =
      ((if i.val = 0 then 1 else 0) - (if i.val + 2 = m + 2 then x else 0)) *
      ((if j.val = 0 then 1 else 0) + (if j.val = m + 1 then y else 0)) / 2 := by
  have ex : (0 : Row m) = i ↔ i.val = 0 := by rw [Fin.ext_iff, Fin.val_zero, eq_comm]
  have ey : (0 : Axis m) = j ↔ j.val = 0 := by rw [Fin.ext_iff, Fin.val_zero, eq_comm]
  have rx : (0 : Row m) = i.rev ↔ i.val + 2 = m + 2 := by
    rw [Fin.ext_iff, Fin.val_zero, Fin.val_rev]; omega
  have ry : (0 : Axis m) = j.rev ↔ j.val = m + 1 := by
    rw [Fin.ext_iff, Fin.val_zero, Fin.val_rev]; omega
  rw [g.blend]
  simp only [mass, ex, ey, rx, ry]
  by_cases a : i.val = 0 <;> by_cases b : i.val + 2 = m + 2 <;>
    by_cases c : j.val = 0 <;> by_cases d : j.val = m + 1 <;> simp only [b, d] <;>
    simp [a, c] <;> ring

private theorem drive_interior (g : Green f) (s : Signs x y) (i : Row m) {j}
    (b : j < m + 1) : force (lifted f x y) i.val j = pulse (m + 2) x y i.val j := by
  let t : Axis m := ⟨j + 1, Nat.succ_lt_succ b⟩
  have e := lifted_interior f s i t
  rw [reflected_mass g] at e
  have h : j + 1 = m + 2 ∨ j + 2 = m + 2 ↔ j + 1 = m + 1 := by omega
  simpa only [force, pulse, interior, t, Nat.add_sub_cancel, Nat.succ_ne_zero, if_false,
    zero_add, h] using e

private theorem seam_y (g : Green f) (s : Signs x y) (i : Row m) :
    force (lifted f x y) i.val (m + 1) = pulse (m + 2) x y i.val (m + 1) := by
  have v := lifted_wave f x y
  have l (a) : lifted f x y a (m + 1 + 1) = y * lifted f x y a 0 := by
    simpa only [Nat.zero_add] using v.shiftY a 0
  have r (a) : lifted f x y a (m + 1 + 2) = y * lifted f x y a 1 := by
    rw [show m + 1 + 2 = 1 + (m + 2) by omega, v.shiftY]
  have b : lifted f x y (i.val + 1) (m + 1) = y * lifted f x y (i.val + 1) 0 := by
    have q := lifted_ix f x y i (0 : Axis m).rev
    rw [blend_y _ _ s.y2, Fin.rev_zero, Fin.val_last, ← lifted_ix _ _ _ i 0] at q
    exact q
  have e := lifted_interior f s i 0
  rw [reflected_mass g] at e
  simp only [Fin.val_zero, if_true, interior] at e
  rw [if_neg (by omega : 0 ≠ m + 1), add_zero] at e
  unfold force pulse
  rw [if_pos (Or.inl rfl), l, l, l, r, b]
  have q := congrArg (fun u => y * u) e
  simp only [Nat.zero_sub, Nat.zero_add] at q
  linarith only [q]

private theorem seam_x (f : Field m (m + 1)) (s : Signs x y) (j : ℕ) :
    force (lifted f x y) (m + 1) j = pulse (m + 2) x y (m + 1) j := by
  have l (r : ℕ) : lifted f x y (m + 1) r = -x * lifted f x y 1 r := by
    have u := lifted_wave f x y
    have r' := Nat.mod_lt r (show 0 < m + 2 by omega)
    let t : Axis m := ⟨r % (m + 2), r'⟩
    have e := lifted_ix f x y (0 : Row m).rev t
    rw [blend_x f (show (-x) * (-x) = 1 by simpa using s.x2), Fin.rev_zero, Fin.val_last,
      ← lifted_ix _ _ _ 0 t, Fin.val_zero] at e
    rw [u.reduce (m + 1) r, u.reduce 1 r, Nat.mod_eq_of_lt (by omega : m + 1 < m + 2),
      Nat.mod_eq_of_lt (by omega : 1 < m + 2), Nat.div_eq_of_lt (by omega : m + 1 < m + 2),
      Nat.div_eq_of_lt (by omega : 1 < m + 2)]
    change lifted f x y (m + 1) (r % (m + 2)) = -x * lifted f x y 1 (r % (m + 2)) at e
    rw [e]
    ring
  have w (r) : lifted f x y (m + 1 + 2) r = x * lifted f x y 1 r := by
    rw [show m + 1 + 2 = 1 + (m + 2) by omega, (lifted_wave f x y).shiftX]
  unfold force pulse
  rw [if_neg (by omega : m + 1 ≠ 0), if_neg (by omega : m + 1 + 2 ≠ m + 2), w, l]
  simp only [show m + 1 + 1 = m + 2 by rfl, lifted_last]
  ring

theorem drive_lifted (g : Green f) (s : Signs x y) : Driven (m + 2) x y (lifted f x y) := by
  intro i a j b
  by_cases e : i = m + 1
  · subst i; exact seam_x f s j
  let t : Row m := ⟨i, by omega⟩
  by_cases h : j = m + 1
  · subst j; exact seam_y g s t
  exact drive_interior g s t (by omega)

end Fault.Lattice

/- An elementary exponent lift, valid also when the odd multiplier is composite. -/
namespace Fault.Lattice

open Arithmetic Finset

variable {z : ℤ} {N p r u : ℕ}

private theorem factor (z : ℤ) (r : ℕ) :
    z^r - 1 = (z - 1) * ∑ i ∈ range r, z^i := by
  induction r with
  | zero => simp
  | succ r ih => rw [sum_range_succ, mul_add, ← ih, pow_succ]; ring

private theorem lift_power (h : (r : ℤ) ∣ z - 1) (k : ℕ) :
    (r : ℤ)^(k + 1) ∣ z^(r^k) - 1 := by
  induction k with
  | zero => simpa using h
  | succ k ih =>
    have l : (r : ℤ) ∣ ∑ i ∈ range r, (z^(r^k))^i := by
      have q : (r : ℤ) ∣ ∑ i ∈ range r, ((z^(r^k))^i - 1) := by
        apply dvd_sum
        intro i _
        rw [← pow_mul, factor z]
        exact dvd_mul_of_dvd_left h _
      rw [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, mul_one] at q
      simpa using dvd_add q (dvd_refl (r : ℤ))
    rw [pow_succ (r : ℤ), pow_succ r, pow_mul, factor (z^(r^k)) r]
    exact mul_dvd_mul ih l

theorem lift_reflection {d k : ℕ} (hr : Odd r) (h : r ∣ p^d + 1) (hu : u ∣ r^k) :
    u ∣ p^(d * r^k) + 1 := by
  have e : (r : ℤ) ∣ -((p : ℤ)^d) - 1 := by
    rw [show -((p : ℤ)^d) - 1 = -(((p : ℤ)^d) + 1) by ring, dvd_neg]
    exact_mod_cast h
  have t := lift_power e k
  have l := dvd_trans (pow_dvd_pow (r : ℤ) (Nat.le_succ k)) t
  rw [(hr.pow (n := k)).neg_pow, ← pow_mul, show -((p : ℤ)^(d * r^k)) - 1 =
      -(((p : ℤ)^(d * r^k)) + 1) by ring, dvd_neg] at l
  exact dvd_trans hu (by exact_mod_cast l)

theorem orders_family {d k : ℕ} (hp : p.Prime) (hl : 4 < p) (hf : 4 ∣ N) (sp : (2 * N) ∣ p - 1)
    (hr : Odd r) (r1 : r.Coprime (2 * N)) (r2 : r.Coprime (p^4 - 1)) (inv : r ∣ p^d + 1)
    (hu : u ∣ r^k) : Orders N p u :=
  ⟨hp, hl, hf, sp, Nat.Coprime.of_dvd_left hu (r1.pow_left k),
    Nat.Coprime.of_dvd_left hu (r2.pow_left k), _, lift_reflection hr inv hu⟩

theorem prime641 : Nat.Prime 641 := by decide +kernel

theorem prime158209 : Nat.Prime 158209 := by
  have bound : ∀ t : ℕ, t < 398 → 2 ≤ t → ¬t ∣ 158209 := by decide +kernel
  apply Nat.prime_def_le_sqrt.mpr
  exact ⟨by decide, fun m l h => bound m (lt_of_le_of_lt h (Nat.sqrt_lt.mpr (by decide))) l⟩

end Fault.Lattice

/- Two explicit arithmetic families. Exponents are unbounded. -/
namespace Fault.Lattice

open Arithmetic Finset

def EitherPrime (a b p : ℕ) := p = a ∨ p = b

def Both := EitherPrime 641 158209
def SmallBoth := EitherPrime 193 257

theorem first_orders (k : ℕ) : ∀ p, Both p → Orders 64 p (17^k) := by
  rintro _ (rfl|rfl)
  · exact orders_family (d := 8) prime641 (by decide) (by decide) (by decide)
      (Nat.odd_iff.mpr (by decide)) (by decide) (by decide) (by decide) (dvd_refl (17^k))
  · exact orders_family (d := 8) prime158209 (by decide) (by decide) (by decide)
      (Nat.odd_iff.mpr (by decide)) (by decide) (by decide) (by decide) (dvd_refl (17^k))

theorem second_orders (a b c : ℕ) : ∀ p, Both p → Orders 64 p (19^a * 23^b * 43^c) := by
  have l : 19^a * 23^b * 43^c ∣ 18791^(a + b + c) := by
    rw [pow_add, pow_add]
    exact mul_dvd_mul (mul_dvd_mul (pow_dvd_pow_of_dvd (by decide) _)
      (pow_dvd_pow_of_dvd (by decide) _)) (pow_dvd_pow_of_dvd (by decide) _)
  rintro _ (rfl|rfl)
  · exact orders_family (d := 693) prime641 (by decide) (by decide) (by decide)
      (Nat.odd_iff.mpr (by decide)) (by decide) (by decide) (by decide +kernel) l
  · exact orders_family (d := 693) prime158209 (by decide) (by decide) (by decide)
      (Nat.odd_iff.mpr (by decide)) (by decide) (by decide) (by decide +kernel) l

end Fault.Lattice

/- An exact Green function certificate for a reflecting square. -/
namespace Fault.Lattice.Base
open Grid Arithmetic

abbrev Data (r : ℕ) := Row r → Axis r → ℤ
variable {r : ℕ}

/-- Generate candidate columns from the left boundary. -/
def cols (r : ℕ) (d : ℤ) (z : List ℤ) : ℕ → List ℤ × List ℤ
  | 0 => ([d], z)
  | k + 1 =>
    let (p, a) := cols r d z k
    (a, List.ofFn fun j : Axis r => 4 * a.getD j.val 0 - p.getD j.val 0 -
      a.getD (prev j).val 0 - a.getD (next j).val 0)

def entry (r : ℕ) (d : ℤ) (z : List ℤ) : Data r := fun i j => (cols r d z i.val).2.getD j.val 0

def stencil (a : Data r) (i j) :=
  4 * a i j - (if i = 0 then 0 else a (prev i) j) -
    (if i = Fin.last r then 0 else a (next i) j) - a i (prev j) - a i (next j)

def grid (d : ℤ) (a : Data r) :=
  decide (0 < d) && ((List.ofFn (id : Row r → Row r)).all fun i =>
    (List.ofFn (id : Axis r → Axis r)).all fun j =>
      decide (stencil a i j = if 0 = i ∧ 0 = j then d else 0))

def H (a : Data r) (i : Row r) (j : Axis r) :=
  a i j + a i.rev j + a i j.rev + a i.rev j.rev
def V (a : Data r) (i : Row r) (j : Axis r) :=
  a i j - a i.rev j - a i j.rev + a i.rev j.rev
def T (a : Data r) (i : Row r) (j : Axis r) :=
  a i j + a i.rev j - a i j.rev - a i.rev j.rev

def simple (d p : ℤ) := decide (p ∣ 2 * d ∧ ¬p^2 ∣ 2 * d)
def Raw (N i j : ℕ) :=
  i % N = 0 ∨ (i % N = 1 ∨ i % N = N - 1) ∧ (j % N = 0 ∨ j % N = N - 1)

def test (N P Q : ℕ) (h v t : ℤ) (i j : ℕ) :=
  decide ((P : ℤ) ∣ h ∧ (P : ℤ) ∣ v ∧ (Q : ℤ) ∣ h ∧ (Q : ℤ) ∣ v ∧
    ((P : ℤ) ∣ t → (Q : ℤ) ∣ t → i % N = 0 ∨
      (i % N = 1 ∨ i % N = N - 1) ∧ (j % N = 0 ∨ j % N = N - 1)) ∧
    (i % 4 = 2 → ¬(P : ℤ) ∣ t ∧ ¬(Q : ℤ) ∣ t))

def marks (P Q : ℕ) (d : ℤ) (a : Data r) :=
  simple d P && simple d Q && ((List.ofFn (id : Row r → Row r)).all fun i =>
    (List.ofFn (id : Axis r → Axis r)).all fun j =>
      test (r + 2) P Q (H a i j) (V a i j) (T a i j) (i.val + 1) j.val)

def Light (f : Field r (r + 1)) (i : Row r) (j : Axis r) (p : ℕ) :=
  Regular p (blend f 1 1 i j) ∧ Regular p (blend f (-1) (-1) i j) ∧
  Pole p (blend f 1 (-1) i j)

def Illuminated (P Q : ℕ) (f : Field r (r + 1)) :=
  ∀ (i : Row r) (j : Axis r), (¬ Raw (r + 2) (i.val + 1) j.val → ∃ p, EitherPrime P Q p ∧ Light f i j p) ∧
    ((i.val + 1) % 4 = 2 → ∀ p, EitherPrime P Q p → Light f i j p)

private theorem stencil_real (a : Data r) (d : ℤ) (i j) :
    rect false (fun i j => (a i j : ℝ) / d) i j = (stencil a i j : ℝ) / d := by
  simp only [rect, line, stencil, true_and, Bool.false_eq_true, false_and, if_false,
    Int.cast_sub, Int.cast_mul, Int.cast_ofNat, Int.cast_ite, Int.cast_zero]
  split_ifs with c b q
  · rw [show next i = i by rw [b, next_last], c, prev_zero]; ring
  · rw [c, prev_zero]; ring
  · rw [q, next_last]; ring
  · ring

theorem to_green {d} {a : Data r} (h : grid d a = true) :
    Green (fun i j => (a i j : ℝ) / d : Field r (r + 1)) := by
  simp only [grid, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_ofFn, id_eq] at h
  intro i j
  have p : (d : ℝ) ≠ 0 := (Int.cast_pos.mpr h.1).ne'
  rw [stencil_real, h.2 i ⟨i, rfl⟩ j ⟨j, rfl⟩]
  simp [mass, ite_div, p]

end Fault.Lattice.Base

/- Arithmetic meaning of the finite checks. -/
namespace Fault.Lattice.Base
open Grid Arithmetic

variable {d : ℤ} {r P Q : ℕ} {a : Data r}

noncomputable def realize (d : ℤ) (a : Data r) : Field r (r + 1) :=
  fun i j => (a i j : ℝ) / d

theorem to_light (i : Row r) (j : Axis r) {p : ℕ} (hp : p.Prime)
    (hd : 0 < d) (hs : simple d p = true)
    (hh : (p : ℤ) ∣ H a i j) (hv : (p : ℤ) ∣ V a i j) (ht : ¬ (p : ℤ) ∣ T a i j) :
    Light (realize d a) i j p := by
  simp only [simple, decide_eq_true_eq] at hs
  have h : (d : ℝ) ≠ 0 := (Int.cast_pos.mpr hd).ne'
  refine ⟨denom_ok hp hs.1 hs.2 hh ?_, denom_ok hp hs.1 hs.2 hv ?_,
    denom_pole hp hs.1 hs.2 ht ?_⟩
  all_goals
    simp only [H, V, T, realize, blend, flipX, flipY, Int.cast_mul, Int.cast_add, Int.cast_sub, Int.cast_ofNat]
    field_simp
    ring

theorem to_illuminated (hp : P.Prime) (hq : Q.Prime) (hd : grid d a = true) (h : marks P Q d a = true) :
    Illuminated P Q (realize d a) := by
  simp only [grid, Bool.and_eq_true, decide_eq_true_eq] at hd
  simp only [marks, Bool.and_eq_true, List.all_eq_true, List.mem_ofFn, id_eq] at h
  intro i j
  have t := h.2 i ⟨i, rfl⟩ j ⟨j, rfl⟩
  simp only [test, decide_eq_true_eq] at t
  obtain ⟨h₁, v₁, h₂, v₂, obs, good⟩ := t
  have e₁ : ¬ (P : ℤ) ∣ T a i j → Light (realize d a) i j P :=
    to_light i j hp hd.1 h.1.1 h₁ v₁
  have e₂ : ¬ (Q : ℤ) ∣ T a i j → Light (realize d a) i j Q :=
    to_light i j hq hd.1 h.1.2 h₂ v₂
  constructor
  · intro s
    by_cases z : (P : ℤ) ∣ T a i j
    · exact ⟨Q, .inr rfl, e₂ (fun k => s (obs z k))⟩
    · exact ⟨P, .inl rfl, e₁ z⟩
  · rintro s _ (rfl|rfl)
    · exact e₁ (good s).1
    · exact e₂ (good s).2

theorem sound (hp : P.Prime) (hq : Q.Prime) (hd : grid d a = true) (h : marks P Q d a = true)
    {f : Field r (r + 1)} (g : Green f) : Illuminated P Q f := by
  have e : f = realize d a := rect_unique (d := false) (fun i j => (g i j).trans ((to_green hd) i j).symm)
  rw [e]
  exact to_illuminated hp hq hd h

end Fault.Lattice.Base

/- Every marked site repeats, up to an invertible sign and scale. -/
namespace Fault.Lattice

open Arithmetic Finset

open Grid
variable {p u m z : ℕ} {g : Grid.Field z (z + 1)} {f : Grid.Field m (m + 1)}
    {K : Type} [_root_.Field K] [CharP K p]

private theorem factor_sign {x y} (s : Signs x y) (h : Gate (z + 2) p u) (i j : ℕ) :
    let v := meanScale u * (x^(i / (z + 2)) * y^(j / (z + 2)))
    Regular p v ∧ Regular p v⁻¹ ∧ v ≠ 0 := by
  have a : x^(i / (z + 2)) * y^(j / (z + 2)) * (x^(i / (z + 2)) * y^(j / (z + 2))) = 1 := by
    rw [mul_mul_mul_comm, ← mul_pow, ← mul_pow, s.x2, s.y2, one_pow, one_pow, one_mul]
  have b : x^(i / (z + 2)) * y^(j / (z + 2)) ≠ 0 := by
    intro e
    rw [e, zero_mul] at a
    exact zero_ne_one a
  have c : (x^(i / (z + 2)) * y^(j / (z + 2)))⁻¹ = x^(i / (z + 2)) * y^(j / (z + 2)) :=
    mul_right_cancel₀ b ((inv_mul_cancel₀ b).trans a.symm)
  have e := ((s.regular p).1.pow (i / (z + 2))).mul ((s.regular p).2.pow (j / (z + 2)))
  obtain ⟨r, t, w⟩ := h.unit_scale
  exact ⟨r.mul e, by rw [mul_inv, c]; exact t.mul e, mul_ne_zero w b⟩

private theorem projected_entry (q : Gate (z + 2) p u) (v : Clear K ((z + 2) * u) (2 * (z + 2)) u)
    (a : Green f) (b : Green g) (n : m + 2 = (z + 2) * u) {x y} (s : Signs x y)
    (i j) (l : 0 < i) (hi : i < m + 2) (hj : j < m + 2)
    {r : Row z} {t : Axis z} (ri : i % (z + 2) = r.val + 1) (tj : j % (z + 2) = t.val) :
    Regular p (wired f (-x) y i j -
      (meanScale u * (x^(i / (z + 2)) * y^(j / (z + 2)))) * blend g (-x) y r t) := by
  have w : Waves ((z + 2) * u) x y (lifted f x y) := by rw [← n]; exact lifted_wave f x y
  have src : Driven ((z + 2) * u) x y (lifted f x y) := by rw [← n]; exact drive_lifted a s
  have eq : lifted f x y i j = wired f (-x) y i j := by
    rw [lifted, repeat_at _ _ _ hi hj]
    simp [body, wired, l.ne']
  have obs : lifted g x y i j = x^(i / (z + 2)) * y^(j / (z + 2)) * blend g (-x) y r t := by
    have h : Waves (z + 2) x y (lifted g x y) := lifted_wave g x y
    rw [h.reduce i j, ri, tj, lifted_ix]
  have e := transfer q v s w (lifted_wave g x y) src (drive_lifted b s) i j
  rwa [eq, obs, ← mul_assoc] at e

theorem propagate (q : Gate (z + 2) p u) (v : Clear K ((z + 2) * u) (2 * (z + 2)) u)
    (a : Green f) (b : Green g) (n : m + 2 = (z + 2) * u)
    (i j) (l : 0 < i) (hi : i < m + 2) (hj : j < m + 2)
    {r : Row z} {t : Axis z} (ri : i % (z + 2) = r.val + 1) (tj : j % (z + 2) = t.val)
    (lit : Base.Light g r t p) :
    Seen p (wired f 1 1 i j / wired f 1 (-1) i j)
      (wired f (-1) (-1) i j / wired f 1 (-1) i j) := by
  have s₁ : Signs (-1) 1 := ⟨by norm_num, by norm_num, .inl rfl⟩
  have s₂ : Signs 1 (-1) := ⟨by norm_num, by norm_num, .inr rfl⟩
  have s₃ : Signs (-1) (-1) := ⟨by norm_num, by norm_num, .inl rfl⟩
  have h := projected_entry q v a b n s₁ i j l hi hj ri tj
  have w := projected_entry q v a b n s₂ i j l hi hj ri tj
  have u' := projected_entry q v a b n s₃ i j l hi hj ri tj
  rw [neg_neg] at h u'
  obtain ⟨A, B, C⟩ := factor_sign s₃ q i j
  exact (lit.2.2.transfer A B C u').seen q.prime
    (regular_transfer lit.1 (factor_sign s₁ q i j).1 h)
    (regular_transfer lit.2.1 (factor_sign s₂ q i j).1 w)

end Fault.Lattice

/- Passing a coarse exceptional residue to a site of the enlarged grid. -/
namespace Fault.Lattice

open Arithmetic Finset

variable {N u d i j : ℕ}

theorem raw_miss (r : 32 ∣ N) (p : 0 < N) (w : Odd u) (h : 2 * d = N * u)
    (v : i ≤ d) (q : Base.Raw N i j) : Miss d i j := by
  have l : 32 ≤ N := Nat.le_of_dvd p r
  obtain ⟨k, b⟩ := w
  have t : d = N * k + N / 2 := by rw [b, mul_add, mul_one, mul_left_comm] at h; omega
  have t1 : d % N = N / 2 := by
    rw [t, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega : N / 2 < N)]
  have t2 : (d - 1) % N = N / 2 - 1 := by
    rw [show d - 1 = N * k + (N / 2 - 1) by omega, Nat.mul_add_mod,
      Nat.mod_eq_of_lt (by omega : N / 2 - 1 < N)]
  have z : (N - 1) % 32 = 31 := by omega
  have a : i % 32 = (i % N) % 32 := (Nat.mod_mod_of_dvd i r).symm
  have c : j % 32 = (j % N) % 32 := (Nat.mod_mod_of_dvd j r).symm
  unfold Base.Raw at q
  refine ⟨?_, ?_, ?_⟩
  · by_contra e
    have g : i = d := by omega
    rw [g, t1] at q
    omega
  · rintro ⟨e, _⟩
    have g : i = d - 1 := by omega
    rw [g, t2] at q
    omega
  · rw [a, c]
    rcases q with q | ⟨b', c'⟩
    · exact Or.inl (by rw [q])
    right
    constructor
    · rcases b' with k|k <;> rw [k] <;> omega
    · rcases c' with k|k <;> rw [k] <;> omega

theorem raw_mod (r : 32 ∣ N) (h : i % 4 = 2) : (i % N) % 4 = 2 := by
  rwa [Nat.mod_mod_of_dvd _ (dvd_trans (by decide : 4 ∣ 32) r)]

end Fault.Lattice

/- The torus Fourier test may be carried out in an algebraic closure. -/
namespace Fault.Lattice

open Arithmetic Finset

def HasField (p n : ℕ) :=
  ∃ (K : Type) (_ : _root_.Field K) (_ : CharP K p) (z : K), Root (2 * n) z

theorem Gate.has_field {N p u : ℕ} (o : Gate N p u) : HasField p (N * u) := by
  letI : Fact p.Prime := ⟨o.prime⟩
  let K := AlgebraicClosure (ZMod p)
  let n := 2 * (N * u)
  have hn : 0 < n := by have := o.pos; have r := o.room; unfold n; positivity
  have hd : ¬ p ∣ n := by
    have hp : ¬ p ∣ 2 * N := by
      intro t
      have h := dvd_trans t o.split
      have q := Nat.le_of_dvd (by have := o.large; omega : 0 < p - 1) h
      have := o.large
      omega
    rw [show n = 2 * N * u by unfold n; ring]
    intro z
    exact (o.prime.dvd_mul.mp z).elim hp o.not_div
  have hz : (n : K) ≠ 0 := mt (CharP.cast_eq_zero_iff K p n).mp hd
  letI : NeZero (n : K) := ⟨hz⟩
  obtain ⟨z, hz'⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot K n
  exact ⟨K, inferInstance, inferInstance, z, hn, hz, hz'.pow_eq_one,
    fun _ a b => hz'.pow_ne_one_of_pos_of_lt a b⟩

end Fault.Lattice

/- Transfer of the base-grid tests to every grid meeting the spectral condition. -/
namespace Fault.Lattice

open Arithmetic Finset

open Grid

variable {m u d r P Q : ℕ} {f : Grid.Field m (m + 1)} {g : Grid.Field r (r + 1)}

theorem family_spectrum (a : Green f) (b : Green g) (n : m + 2 = (r + 2) * u) (h : m + 2 = 2 * d)
    (p : 32 ∣ r + 2) (orders : ∀ t, EitherPrime P Q t → Gate (r + 2) t u)
    (obs : Base.Illuminated P Q g) :
    Spectrum (EitherPrime P Q) d (wired f 1 1) (wired f (-1) (-1)) (wired f 1 (-1)) := by
  have o := (orders P (.inl rfl)).odd
  intro i lo hi j hj
  have am : i % (r + 2) < r + 2 := Nat.mod_lt _ (by omega)
  have aj : j % (r + 2) < r + 2 := Nat.mod_lt _ (by omega)
  have unseen := raw_miss (j := j) p (by omega) o (h.symm.trans n) hi
  by_cases z : i % (r + 2) = 0
  · refine ⟨fun q => (q (unseen (.inl z))).elim, ?_⟩
    intro k
    have t := raw_mod p k
    rw [z, Nat.zero_mod] at t
    contradiction
  let x : Row r := ⟨i % (r + 2) - 1, by omega⟩
  let y : Axis r := ⟨j % (r + 2), by omega⟩
  have ri : i % (r + 2) = x.val + 1 := by change i % (r + 2) = i % (r + 2) - 1 + 1; omega
  have tj : j % (r + 2) = y.val := rfl
  have see (t) (hp : EitherPrime P Q t) (l : Base.Light g x y t) :
      Seen t (wired f 1 1 i j / wired f 1 (-1) i j)
        (wired f (-1) (-1) i j / wired f 1 (-1) i j) := by
    have q := orders t hp
    obtain ⟨K, inst, cp, w, v⟩ := q.has_field
    have g₀ : (u : K) ≠ 0 := mt (CharP.cast_eq_zero_iff K t _).mp q.not_div
    exact propagate q (clear_of_confined v g₀ q.confined)
      a b n i j lo (by omega) (by omega) ri tj l
  constructor
  · intro l
    have w : ¬ Base.Raw (r + 2) (x.val + 1) y.val := by
      rw [← ri, ← tj]
      simpa only [Base.Raw, Nat.mod_mod] using mt unseen l
    obtain ⟨t, hp, gp⟩ := (obs x y).1 w
    exact ⟨t, hp, see _ hp gp⟩
  · intro l t hp
    exact see t hp ((obs x y).2 (by rw [← ri]; exact raw_mod p l) t hp)

def DyadicInput :=
  ∀ (d : ℕ) (H V T : Columns), 16 ∣ d → 16 ≤ d → Quarter d H V T → Classified d H V T

theorem family_from_input (n : m + 2 = (r + 2) * u) (p : 32 ∣ r + 2)
    (orders : ∀ t, EitherPrime P Q t → Gate (r + 2) t u)
    (base : ∀ g : Grid.Field r (r + 1), Green g → Base.Illuminated P Q g)
    (dyadic : DyadicInput) : Claim m := by
  obtain ⟨f, h⟩ := green_exists m
  obtain ⟨g, b⟩ := green_exists r
  have w := dvd_mul_of_dvd_left p u
  have e : m + 2 = 2 * (m / 2 + 1) := by omega
  have palette : Palette (EitherPrime P Q) (2 * ((↑(m / 2 + 1) : ℝ))) := by
    refine ⟨by positivity, ⟨((m / 2 + 1 : ℕ) : ℝ), Regular.nat .., by simp⟩, ⟨P, .inl rfl⟩, ?_⟩
    intro t ht
    have x := orders t ht
    exact_mod_cast Nat.not_dvd_of_pos_of_lt (by decide : 0 < 2) (by have := x.large; omega : 2 < t)
  exact even_certified h e palette
    (dyadic _ _ _ _ (by omega) (by omega) (h.quarter e (by omega)))
    (family_spectrum h b n e p orders (base _ b))

end Fault.Lattice
