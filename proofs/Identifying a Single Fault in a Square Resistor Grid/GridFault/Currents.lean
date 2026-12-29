import GridFault.Green

/-!
# Corner and displaced drives from one Green column
-/

noncomputable section

/- Fold across the middle row. The two positive coordinates vary strictly
in opposite directions along a row and both decrease down a column. -/
namespace Fault.Grid

variable {r s : ℕ}

def top (f : Field r s) : Field r s := fun i j => f i j + f i.rev j
def bottom (f : Field r s) : Field r s := fun i j => top f i j.rev
def side (f : Field r s) : Field r s := fun i j => f i j - f i j.rev
def coord (f : Field r s) : Field r s := fun i j => side f i j / bottom f i j

@[simp] theorem top_rev (f : Field r s) (i j) :
    top f i.rev j = top f i j := by simp [top, add_comm]
@[simp] theorem bottom_rev (f : Field r s) (i j) :
    bottom f i.rev j = bottom f i j := top_rev ..
@[simp] theorem side_rev (f : Field r s) (i j) :
    side f i j.rev = -side f i j := by simp [side]

theorem linear_identity (f : Field r s) (i j) :
    top f i j = bottom f i j + side f i j + side f i.rev j := by
  simp only [bottom, top, side]
  ring

variable {f : Field r (s + 1)}

theorem Green.top_pos (hf : Green f) (i j) : 0 < top f i j :=
  add_pos (hf.pos _ _) (hf.pos _ _)

theorem Green.bottom_pos (hf : Green f) (i j) : 0 < bottom f i j :=
  hf.top_pos _ _

theorem Green.side_pos (hf : Green f) (i) {j : Row (s + 1)} (hj : j < j.rev) :
    0 < side f i j := sub_pos.mpr (hf.decreases i hj)

theorem Green.coord_x (hf : Green f) {i k : Row r} {j : Row (s + 1)} (hik : i < k) (hj : j < j.rev) :
    coord f k j < coord f i j := by
  have h₁ : side f k j * f i j.rev < side f i j * f k j.rev := by
    unfold side
    linarith only [hf.tp hik hj]
  have h₂ := hf.mirror hik j.rev j.rev
  have h₃ : side f k j * f i.rev j.rev < side f i j * f k.rev j.rev := by
    apply lt_of_mul_lt_mul_right _ (hf.pos i j.rev).le
    linarith only [mul_lt_mul_of_pos_right h₁ (hf.pos i.rev j.rev),
      mul_lt_mul_of_pos_left h₂ (hf.side_pos i hj)]
  apply (div_lt_div_iff₀ (hf.bottom_pos k j) (hf.bottom_pos i j)).mpr
  simpa only [bottom, top, mul_add] using add_lt_add h₁ h₃

theorem Green.coord_y (hf : Green f) (i) {j l : Row (s + 1)} (h : j < l) (hl : l < l.rev) :
    coord f i l < coord f i j := by
  have he := Fin.rev_lt_rev.mpr h
  have h₁ : side f i l < side f i j := sub_lt_sub (hf.decreases i h) (hf.decreases i he)
  have h₂ : bottom f i j < bottom f i l :=
    add_lt_add (hf.decreases i he) (hf.decreases i.rev he)
  apply (div_lt_div_iff₀ (hf.bottom_pos i l) (hf.bottom_pos i j)).mpr
  exact (mul_lt_mul_of_pos_left h₂ (hf.side_pos i hl)).trans
    (mul_lt_mul_of_pos_right h₁ (hf.bottom_pos i l))

private theorem not_left (hf : Green f) {i k : Row r} {j l : Row (s + 1)} (hj : j < j.rev) (hl : l < l.rev)
    (h : coord f i j = coord f k l) (g : coord f i.rev j = coord f k.rev l) :
    ¬ i < k := by
  intro hik
  rcases lt_trichotomy j l with h₁ | rfl | h₁
  · exact ((hf.coord_y k h₁ hl).trans (hf.coord_x hik hj)).ne h.symm
  · exact (hf.coord_x hik hj).ne h.symm
  · exact ((hf.coord_y i.rev h₁ hj).trans (hf.coord_x (Fin.rev_lt_rev.mpr hik) hl)).ne g

theorem Green.inject (hf : Green f) {i k : Row r} {j l : Row (s + 1)} (hj : j < j.rev) (hl : l < l.rev)
    (h : coord f i j = coord f k l) (g : coord f i.rev j = coord f k.rev l) :
    i = k ∧ j = l := by
  have eq := le_antisymm (le_of_not_gt (not_left hf hl hj h.symm g.symm))
    (le_of_not_gt (not_left hf hj hl h g))
  subst k
  refine ⟨rfl, ?_⟩
  rcases lt_trichotomy j l with h₁ | he | h₁
  · exact ((hf.coord_y i h₁ hl).ne h.symm).elim
  · exact he
  · exact ((hf.coord_y i h₁ hj).ne h).elim

end Fault.Grid

namespace Fault.Grid
noncomputable section

variable {m : ℕ}

theorem flow_transpose (p : Port (Node m)) (i j) :
    flow p (.inr (i, j)) = flow (p.1.swap, p.2.swap) (.inl (i, j)) :=
  (flow_eq ((transposition m).move (unit_spec p)) (.inl (i, j))).symm

theorem flow_test (e : Edge m) (i : Fin 3) :
    current m e i = flow (tests m i) e := (flow_eq (healthy_spec m i) e).symm

def push (p : Node m) : Field m (m + 1) := fun i j =>
  (if p = (i.castSucc, j) then 1 else 0) - (if p = (i.succ, j) then 1 else 0)

theorem westPush (y : Axis m) (i j) :
    push ((0, y) : Node m) i j = mass 0 y i j := by
  have a : (0 : Axis m) = i.castSucc ↔ (0 : Row m) = i := by
    rw [← Fin.castSucc_zero (n := m)]; exact Fin.castSucc_inj
  have b : (0 : Axis m) ≠ i.succ := (Fin.succ_ne_zero i).symm
  simp only [push, mass, Prod.mk.injEq, a, b, false_and, if_false, sub_zero]

theorem eastPush (y : Axis m) (i j) :
    push ((Fin.last (m + 1), y) : Node m) i j = -mass 0 y i.rev j := by
  have a : Fin.last (m + 1) ≠ i.castSucc := (Fin.castSucc_ne_last i).symm
  have b : Fin.last (m + 1) = i.succ ↔ (0 : Row m) = i.rev := by
    rw [← Fin.succ_last, Fin.succ_inj]
    constructor
    · intro h; rw [← h, Fin.rev_last]
    · intro h; simpa using congrArg Fin.rev h
  simp only [push, mass, Prod.mk.injEq, a, b, false_and, if_false, zero_sub]

theorem southPush (i : Row m) (j : Axis m) :
    mass 0 (Fin.last (m + 1)) i j = mass 0 0 i j.rev := by
  have b : Fin.last (m + 1) = j ↔ (0 : Axis m) = j.rev := by
    constructor
    · intro h; rw [← h, Fin.rev_last]
    · intro h; simpa using congrArg Fin.rev h
  simp only [mass, b]

theorem formula (p : Port (Node m)) (g : Field m (m + 1))
    (hs : ∀ i j, rect false g i j = push p.1 i j - push p.2 i j) (i j) :
    flow p (.inl (i, j)) = g i j := by
  have h : hor (unit p) = g := by
    apply rect_unique (d := false)
    intro a b
    rw [h_difference, hs, (balance _ _).mp (unit_spec p), (balance _ _).mp (unit_spec p)]
    unfold supply push
    ring
  exact congrFun (congrFun h i) j

variable {g : Field m (m + 1)}

theorem Green.AB (hg : Green g) (i j) :
    flow (A m, B m) (.inl (i, j)) = top g i j := by
  apply formula _ (fun x y => g x y + flipX g x y)
  intro x y
  unfold Green at hg
  simp only [A, B, rect_add, rect_flipX, hg, westPush, eastPush, sub_neg_eq_add]

theorem Green.AC (hg : Green g) (i j) :
    flow (A m, C m) (.inl (i, j)) = side g i j := by
  apply formula _ (fun x y => g x y - flipY g x y)
  intro x y
  unfold Green at hg
  simp only [A, C, rect_sub, rect_flipY, hg, westPush, southPush]

theorem Green.BD (hg : Green g) (i j) :
    flow (B m, D m) (.inl (i, j)) = -side g i.rev j := by
  rw [side, neg_sub]
  apply formula _ (fun x y => flipY (flipX g) x y - flipX g x y)
  intro x y
  unfold Green at hg
  simp only [B, D, rect_sub, rect_flipY, rect_flipX, hg, eastPush, southPush]
  ring

theorem Green.CD (hg : Green g) (i j) :
    flow (C m, D m) (.inl (i, j)) = bottom g i j := by
  apply formula _ (fun x y => flipY g x y + flipY (flipX g) x y)
  intro x y
  unfold Green at hg
  simp only [C, D, rect_add, rect_flipY, rect_flipX, hg, westPush, eastPush, southPush, sub_neg_eq_add]

end
end Fault.Grid

/- The displaced probe. The rectangle operators in the two directions
commute, so applying one to the corner Green function moves its source. -/
namespace Fault.Grid

variable {m r s : ℕ}

def strike (g : Field r s) : Field r s := fun i j => line true (fun a => g a j) i
def liftY (g : Field r s) : Field r s := fun i j => line false (g i) j

theorem commute (g : Field r s) (i j) : strike (liftY g) i j = liftY (strike g) i j := by
  unfold strike liftY
  simp only [line, Bool.false_eq_true, false_and, true_and, if_false, add_zero]
  split_ifs <;> ring

theorem rect_strike (g : Field r s) (i j) :
    rect false (strike g) i j = strike (rect false g) i j := by
  have e : rect false g = fun i j => strike g i j + liftY g i j := rfl
  rw [e]
  change strike (strike g) i j + liftY (strike g) i j = _
  rw [← commute]
  unfold strike
  rw [line_add]

theorem rect_lift (g : Field r s) (i j) :
    rect false (liftY g) i j = liftY (rect false g) i j := by
  have e : rect false g = fun i j => strike g i j + liftY g i j := rfl
  rw [e]
  change strike (liftY g) i j + liftY (liftY g) i j = _
  rw [commute]
  unfold liftY
  rw [line_add]

theorem one_step (v : ℝ) (i : Axis m) :
    line false (fun t => if 0 = t then v else 0) i =
      (if 0 = i then v else 0) - (if 1 = i then v else 0) := by
  have nz (k : Axis m) : (0 : Axis m) ≠ next k := by
    induction k using Fin.lastCases with
    | last => simp
    | cast k => rw [next_cast]; exact (Fin.succ_ne_zero k).symm
  induction i using Fin.cases with
  | zero => simp [line, nz]
  | succ i =>
    have h : (1 : Axis m) = i.succ ↔ (0 : Row m) = i := by
      change Fin.succ (0 : Row m) = i.succ ↔ _
      exact Fin.succ_inj
    have he : (0 : Axis m) = i.castSucc ↔ (0 : Row m) = i := by
      rw [← Fin.castSucc_zero (n := m)]; exact Fin.castSucc_inj
    have no := (Fin.succ_ne_zero i).symm
    simp only [line, prev_succ, h, he, no, nz, if_false, Bool.false_eq_true, false_and, add_zero, sub_self]

theorem strike_source (i : Row m) (j : Axis m) :
    strike (mass 0 0) i j = push (A m) i j - push (E m) i j := by
  let v : ℝ := if 0 = j then 1 else 0
  let u (t : Axis m) := if (0 : Axis m) = t then v else 0
  have du : diff u = fun x => mass 0 0 x j := by
    funext k
    have h : (0 : Axis m) = k.castSucc ↔ (0 : Row m) = k := by
      rw [← Fin.castSucc_zero (n := m)]; exact Fin.castSucc_inj
    have no := (Fin.succ_ne_zero k).symm
    simp only [diff, u, h, no, mass, v, ite_and, if_false, sub_zero]
  unfold strike
  rw [← du, line_diff]
  unfold u
  rw [one_step, one_step]
  simp only [A, E, push, Prod.mk.injEq, ite_and, v]
  ring

theorem lift_source (i : Row m) (j : Axis m) :
    liftY (mass 0 0) i j = push (A m) i j - push (E m).swap i j := by
  let v : ℝ := if (0 : Row m) = i then 1 else 0
  have e : mass (0 : Row m) (0 : Axis m) i = fun j => if 0 = j then v else 0 := by
    funext j
    simp only [mass, v, ite_and]
    split_ifs <;> rfl
  rw [liftY, e, one_step]
  change _ = push ((0, 0) : Node m) i j - push ((0, 1) : Node m) i j
  rw [westPush, westPush]
  simp only [mass, v, ite_and]
  split_ifs <;> rfl

variable {g : Field m (m + 1)}

theorem Green.ED (hg : Green g) (i j) :
    flow (E m, D m) (.inl (i, j)) = g i j + g i.rev j.rev - strike g i j := by
  apply formula _ (fun x y => (g x y + flipY (flipX g) x y) - strike g x y)
  intro a b
  have h : rect false g = mass 0 0 := funext fun i => funext (hg i)
  rw [rect_sub, rect_add, rect_strike, rect_flipY, rect_flipX, h, strike_source]
  simp only [A, D, westPush, eastPush, southPush]
  ring

theorem Green.EDv (hg : Green g) (i j) :
    flow (E m, D m) (.inr (i, j)) = g i j + g i.rev j.rev - liftY g i j := by
  rw [flow_transpose]
  apply formula _ (fun x y => (g x y + flipY (flipX g) x y) - liftY g x y)
  intro a b
  have h : rect false g = mass 0 0 := funext fun i => funext (hg i)
  rw [rect_sub, rect_add, rect_lift, rect_flipY, rect_flipX, h, lift_source]
  rw [show (D m).swap = D m from rfl]
  simp only [A, D, westPush, eastPush, southPush]
  ring

end Fault.Grid
