import GridFault.Finite.Range
import GridFault.Geometry.Order
import GridFault.Odd.Wedge
import GridFault.Odd.Windows
import GridFault.Primitive

/-!
# Ordering a lower horizontal against a right vertical
-/

noncomputable section

/- A discrete maximum principle on a triangle below an anti-diagonal.
The second coordinate may be restricted by an additional straight wall. -/
namespace Fault.Grid

variable {r : ℕ}

def triBox (k : Bool) (f : Field r r) (i j) :=
  line k (fun a => f a j) i + line k (f i) j

theorem triangle_pos (k : Bool) (f : Field r r) (l : Row r)
    (wall : ∀ i j, l ≤ j → i = j.rev → 0 ≤ f i j)
    (load : ∀ i j, l ≤ j → i < j.rev → 0 < f i j ∨
      (l ≤ prev j ∧ 0 ≤ triBox k f i j ∧ (i = 0 → j = 0 → 0 < triBox k f i j)))
    (x y : Row r) (hy : l ≤ y) (hx : x < y.rev) : 0 < f x y := by
  by_contra! fail
  let P (p : Row r × Row r) := l ≤ p.2 ∧ p.1 < p.2.rev
  obtain ⟨⟨i, j⟩, ⟨lj, h⟩, lo, st⟩ := first_minimum P (fun p => f p.1 p.2)
    (fun p => p.1.val + p.2.val) (x, y) ⟨hy, hx⟩
  change l ≤ j at lj
  change i < j.rev at h
  have neg : f i j ≤ 0 := (lo (x, y) ⟨hy, hx⟩).trans fail
  obtain ⟨lp, e, q⟩ := (load i j lj h).resolve_left (not_lt.mpr neg)
  have low (a b : Row r) (u : l ≤ b) (v : a ≤ b.rev) : f i j ≤ f a b := by
    rcases v.eq_or_lt with w|w
    · exact neg.trans (wall a b u w)
    · exact lo (a, b) ⟨u, w⟩
  have xi := (prev_le i).trans_lt h
  have yj := h.trans_le (Fin.rev_le_rev.mpr (prev_le j))
  have a := line_min (f := fun w => f w j) (i := i) k neg
    (low _ _ lj xi.le) (low _ _ lj (lt_next_bound h))
  have b := line_min (f := f i) (i := j) k neg (low _ _ lp yj.le)
    (low _ _ (lj.trans (le_next j)) (by rw [rev_next]; exact prev_bound h))
  unfold triBox at e q
  have left := (a.2 (by linarith only [e, b.1])).1
  have down := (b.2 (by linarith only [e, a.1])).1
  have d : i.val + j.val ≤ (prev i).val + j.val := st (prev i, j) ⟨lj, xi⟩ left
  have t : i.val + j.val ≤ i.val + (prev j).val := st (i, prev j) ⟨lp, yj⟩ down
  have iz : i = 0 := by by_contra z; have := prev_lt z; omega
  have jz : j = 0 := by by_contra z; have := prev_lt z; omega
  linarith only [q iz jz, a.1, b.1]

end Fault.Grid

/- The difference between the first two signed currents turns at
the diagonal. The two cuts immediately on the diagonal give a tie. -/
namespace Fault.Grid

variable {m : ℕ} {i j : Row m} {f : Field m (m + 1)}

theorem Kernel.anti_triangle {p : Field m m} (hp : Kernel true p) (e : i < j) :
    p i.rev j < p i j.rev := by
  let u : Field m m := fun x y => p x y - p x.rev y.rev
  have h : 0 < u i j.rev := by
    apply triangle_pos true u 0 _ _ _ _ (Fin.zero_le _) (show i < j.rev.rev by simpa)
    · intro x y _ t
      rw [t]
      simp only [u, Fin.rev_rev, Square.kernel_symm hp y.rev y, sub_self, le_refl]
    · intro a b _ ab
      have z : (0 : Row m) ≠ b.rev := (lt_of_le_of_lt (Fin.zero_le a) ab).ne
      have t : triBox true u a b = mass 0 0 a b := by
        change rect true (fun x y => p x y - flipX (flipY p) x y) a b = _
        rw [rect_sub, rect_flipX, rect_flipY, hp, hp]
        simp [mass, z]
      exact Or.inr ⟨Fin.zero_le _, by rw [t]; apply mass_nonneg, by
        intro l r; rw [t, l, r]; simp [mass]⟩
  simpa only [u, Fin.rev_rev, sub_pos] using h

def minusField (f : Field m (m + 1)) (i : Row m) (j : Axis m) := top f i j - side f i j
def plusField (f : Field m (m + 1)) (i : Row m) (j : Axis m) := top f i j + side f i j

theorem Green.minus_pos (g : Green f) (i j) : 0 < minusField f i j := by
  simp only [minusField, top, side]
  linarith only [g.pos i.rev j, g.pos i j.rev]

theorem Green.minus_row_step (g : Green f) (ij : j ≤ i) :
    minusField f i j.succ ≤ minusField f i j.castSucc := by
  have a : diff (f i) j.rev ≤ diff (f i.rev) j := by
    rcases ij.eq_or_lt with rfl|h
    · exact (Square.kernel_symm g.dirichlet _ _).le
    · have h₁ := g.dirichlet.anti_triangle h
      rw [Square.kernel_symm g.dirichlet j i.rev,
        Square.kernel_symm g.dirichlet j.rev i] at h₁
      exact h₁.le
  simp only [minusField, top, side, Fin.rev_succ, Fin.rev_castSucc]
  unfold diff at a
  linarith

theorem Green.minus_row (g : Green f) {j l : Axis m}
    (jl : j ≤ l) (li : l.val ≤ i.val + 1) : minusField f i l ≤ minusField f i j := by
  induction l using Fin.induction with
  | zero => rw [le_antisymm jl (Fin.zero_le _)]
  | succ l ih =>
    rcases jl.eq_or_lt with rfl|lt
    · exact le_rfl
    have p := g.minus_row_step (i := i) (j := l) (Nat.le_of_succ_le_succ li)
    exact p.trans (ih (Nat.le_of_lt_succ lt) (by change l.val ≤ i.val + 1; change l.val + 1 ≤ i.val + 1 at li; omega))

end Fault.Grid

/- Take the horizontal part of the Neumann Laplacian. It commutes
with the full operator. The two potentials are transposes. -/
namespace Fault.Grid.Diagonal

variable {r m : ℕ}

def dx (v : Field r r) : Field r r := fun i j => line false (fun a => v a j) i

def turn (v : Field r r) : Field r r := fun i j => v j i

def topV (m : ℕ) : Field (m + 1) (m + 1) := fun i j => unit (A m, B m) (i, j)
def leftV (m : ℕ) := turn (topV m)

theorem commute (f : Field r r) (i j) :
    triBox false (dx f) i j = dx (triBox false f) i j := by
  simp only [triBox, dx, line, Bool.false_eq_true, false_and, if_false, add_zero]
  ring

theorem drive_top (i j : Axis m) :
    triBox false (topV m) i j = mass 0 0 i j - mass (Fin.last (m + 1)) 0 i j := by
  have e := (balance _ _).mp (unit_spec (A m, B m)) (i, j)
  simpa only [triBox, line, Bool.false_eq_true, false_and, if_false, add_zero, topV, lap,
    supply, A, B, mass, Prod.mk.injEq] using e

theorem drive_left (i j : Axis m) :
    triBox false (leftV m) i j = mass 0 0 i j - mass 0 (Fin.last (m + 1)) i j := by
  have h : triBox false (leftV m) i j = triBox false (topV m) j i := add_comm ..
  rw [h, drive_top]
  simp only [mass, and_comm]

theorem swap_flux (i j : Axis m) :
    dx (leftV m) i j = mass 0 0 i j - mass 0 (Fin.last (m + 1)) i j - dx (topV m) j i := by
  rw [← drive_left]
  exact (add_sub_cancel_right _ _).symm

def W (m : ℕ) : Field (m + 1) (m + 1) :=
  fun i j => dx (topV m) i j - dx (leftV m) i j + mass (Fin.last (m + 1)) 0 i j

def S (m : ℕ) : Field (m + 1) (m + 1) :=
  fun i j => dx (topV m) i j + dx (leftV m) i j

theorem symmetric (i j : Axis m) : W m i j = W m j i := by
  simp only [W, swap_flux, mass, and_comm]
  ring

theorem S_eq (i : Axis m) : S m i i = mass 0 0 i i := by
  have z : (0 : Axis m) ≠ Fin.last (m + 1) := (show (0 : Axis m) < Fin.last (m + 1) from Nat.succ_pos _).ne
  have p : mass 0 (Fin.last (m + 1)) i i = 0 := by
    unfold mass
    split
    · next h => exact (z (h.1.trans h.2.symm)).elim
    · rfl
  rw [S, swap_flux, p]
  ring

theorem top_edge {f : Field m (m + 1)} (g : Green f) (i : Row m) (j : Axis m) :
    topV m i.castSucc j - topV m i.succ j = top f i j := g.AB _ _

theorem left_edge {f : Field m (m + 1)} (g : Green f) (i : Row m) (j : Axis m) :
    leftV m i.castSucc j - leftV m i.succ j = side f i j := by
  have h := flow_transpose (A m, B m) i j
  exact h.trans (g.AC _ _)

theorem x_move (v : Field (m + 1) (m + 1)) (i : Fin m) (j : Axis m) :
    dx v i.succ.castSucc j =
    (v i.succ.castSucc j - v i.succ.succ j) -
    (v i.castSucc.castSucc j - v i.castSucc.succ j) := by
  simp only [dx, line, Bool.false_eq_true, false_and, if_false, add_zero, next_cast]
  rw [← Fin.succ_castSucc, prev_succ]
  ring

theorem x_begin (v : Field (m + 1) (m + 1)) (j : Axis m) :
    dx v 0 j = v (0 : Row m).castSucc j - v (0 : Row m).succ j := by
  simp [dx, line, ← next_cast]

end Fault.Grid.Diagonal

namespace Fault.Grid.Diagonal
variable {m : ℕ} {f : Field m (m + 1)}

theorem W_inner (g : Green f) (i : Fin m) (j : Axis m) :
    W m i.succ.castSucc j = minusField f i.succ j - minusField f i.castSucc j := by
  have z := (Fin.castSucc_ne_last i.succ).symm
  simp only [W, minusField, x_move, top_edge g, left_edge g, mass, z, false_and, if_false]
  ring

theorem S_inner (g : Green f) (i : Fin m) (j : Axis m) :
    S m i.succ.castSucc j = plusField f i.succ j - plusField f i.castSucc j := by
  simp only [S, plusField, x_move, top_edge g, left_edge g]
  ring

theorem W_left (g : Green f) (j : Axis m) : 0 < W m 0 j := by
  have z : Fin.last (m + 1) ≠ (0 : Axis m) := (show (0 : Axis m) < Fin.last (m + 1) from Nat.succ_pos _).ne'
  simp only [W, x_begin, top_edge g, left_edge g, mass, z, false_and, if_false, add_zero]
  exact g.minus_pos _ _

theorem W_lap {i j : Axis m} (h : i < j.rev) : triBox false (W m) i j = 0 := by
  have a := (h.trans_le (Fin.le_last _)).ne'
  have b : Fin.last (m + 1) ≠ j := by
    intro e
    rw [← e, Fin.rev_last] at h
    exact not_lt.mpr (Fin.zero_le _) h
  have w : triBox false (W m) i j =
      dx (triBox false (topV m)) i j - dx (triBox false (leftV m)) i j +
      triBox false (mass (Fin.last (m + 1)) 0) i j := by
    rw [← commute, ← commute]
    unfold triBox W
    simp only [line_sub, line_add]
    ring
  rw [w]
  have u : triBox false (topV m) = fun x y => mass 0 0 x y - mass (Fin.last (m + 1)) 0 x y :=
      funext fun _ => funext fun _ => drive_top ..
  have v : triBox false (leftV m) = fun x y => mass 0 0 x y - mass 0 (Fin.last (m + 1)) x y :=
      funext fun _ => funext fun _ => drive_left ..
  rw [u, v]
  simp only [dx, triBox, line, Bool.false_eq_true, false_and, if_false, add_zero, mass, a, b, and_false]
  ring

theorem S_lap {i j : Axis m} (a : (0 : Axis m) ≠ j) (b : Fin.last (m + 1) ≠ j) :
    triBox false (S m) i j = 0 := by
  have w : triBox false (S m) i j =
      dx (triBox false (topV m)) i j + dx (triBox false (leftV m)) i j := by
    rw [← commute, ← commute]
    unfold triBox S
    simp only [line_add]
    ring
  rw [w]
  change line false (fun k => triBox false (topV m) k j) i +
    line false (fun k => triBox false (leftV m) k j) i = _
  simp [line, drive_top, drive_left, mass, a, b]

theorem minus_flip (f : Field m (m + 1)) (i j) :
    minusField f i.rev j.rev = minusField f i j := by
  simp only [minusField, top, side, Fin.rev_rev]
  ring

theorem W_wall (g : Green f) (i : Axis m) : 0 ≤ W m i i.rev := by
  induction i using Fin.lastCases with
  | last =>
    rw [Fin.rev_last, symmetric]
    exact (W_left g _).le
  | cast i =>
    induction i using Fin.cases with
    | zero => exact (W_left g _).le
    | succ i =>
      have h := symmetric i.succ.castSucc (Fin.rev i.succ.castSucc)
      rw [Fin.rev_castSucc, Fin.rev_succ, Fin.succ_castSucc] at h ⊢
      rw [W_inner g, W_inner g] at h
      have p := minus_flip f i.castSucc i.rev.succ.castSucc
      have q := minus_flip f i.succ i.rev.succ.castSucc
      simp only [Fin.rev_castSucc, Fin.rev_succ, Fin.succ_castSucc, Fin.rev_rev] at p q
      rw [W_inner g]
      linarith

end Fault.Grid.Diagonal

namespace Fault.Grid.Diagonal

variable {m : ℕ} {f : Field m (m + 1)} {i j t : Axis m}

theorem W_positive (g : Green f) (h : i < j.rev) : 0 < W m i j := by
  apply triangle_pos false (W m) 0 _ _ i j (Fin.zero_le _) h
  · intro a b _ y
    rw [y]
    simpa only [Fin.rev_rev] using W_wall g b.rev
  · intro a b _ l
    by_cases e : a = 0
    · exact .inl (e.symm ▸ W_left g b)
    · exact .inr ⟨Fin.zero_le _, (W_lap l).ge, fun z => (e z).elim⟩

theorem center_zero (g : Green f) (ht : t.rev = t) (h : i < t) : dx (leftV m) i t = 0 := by
  induction i using Fin.lastCases with
  | last => exact (not_lt_of_ge (Fin.le_last _) h).elim
  | cast i =>
    induction i using Fin.cases with
    | zero =>
      rw [Fin.castSucc_zero, x_begin, left_edge g, side, ht, sub_self]
    | succ i =>
      simp only [x_move, left_edge g, side, ht, sub_self]

theorem S_center (g : Green f) (ht : t.rev = t) (h : i < t) : 0 < S m i t := by
  have a := W_positive g (i := i) (j := t) (by rwa [ht])
  have x := (h.trans_le (Fin.le_last _)).ne'
  simpa only [W, S, center_zero g ht h, mass, x, false_and, if_false, sub_zero, add_zero] using a

theorem S_positive (g : Green f) (ht : t.rev = t) (h : i < j) (l : j ≤ t) : 0 < S m i j := by
  have e : 0 < flipY (S m) i j.rev := by
    apply triangle_pos false (flipY (S m)) t _ _ i j.rev
      (by simpa only [ht] using Fin.rev_le_rev.mpr l)
      (by rwa [Fin.rev_rev])
    · intro a b _ z
      rw [flipY, z, S_eq]
      exact mass_nonneg ..
    · intro a b tb p
      rcases tb.eq_or_lt with y|y
      · left
        rw [← y, ht] at p
        rw [flipY, ← y, ht]
        exact S_center g ht p
      right
      have v : (0 : Axis m) ≠ b.rev := ((Fin.zero_le a).trans_lt p).ne
      have w : Fin.last (m + 1) ≠ b.rev := by
        intro z
        have k := congrArg Fin.rev z
        rw [Fin.rev_rev, Fin.rev_last] at k
        exact ((Fin.zero_le t).trans_lt y).ne k
      have q : triBox false (flipY (S m)) a b = 0 := by
        unfold triBox flipY
        rw [line_rev]
        exact S_lap v w
      exact ⟨prev_bound y, q.ge, fun _ z => (((Fin.zero_le t).trans_lt y).ne z.symm).elim⟩
  simpa only [flipY, Fin.rev_rev] using e

end Fault.Grid.Diagonal

/- With the displaced third measurement a repeated upper signature
cannot have equal rows. On the left the two indices move oppositely. -/
namespace Fault.Grid
open Region

variable {m : ℕ} {f : Field m (m + 1)} {s u : Site m}
  {i : Row m} {j l : Axis m} {t : ℝ}

theorem Green.recip_slope (g : Green f) (i : Row m) (hj : j < j.rev) :
    (slope f i j)⁻¹ = 1 + (tilt f i j)⁻¹ + (coord f i j)⁻¹ := by
  rw [slope, tilt, coord, inv_div, inv_div, inv_div, linear_identity]
  have a := g.side_pos i hj
  field_simp
  ring

theorem Green.slope_y (g : Green f) (hi : i ≤ i.rev) (jl : j < l) (hl : l < l.rev) :
    slope f i l < slope f i j := by
  have hj := jl.trans (hl.trans (Fin.rev_lt_rev.mpr jl))
  have p : 0 < tilt f i l := div_pos (g.side_pos _ hl) (g.side_pos _ hl)
  have q : 0 < coord f i l := div_pos (g.side_pos _ hl) (g.bottom_pos ..)
  have v : tilt f i l ≤ tilt f i j := by
    rcases hi.eq_or_lt with h|h
    · simp only [tilt, ← h, div_self (g.side_pos i hl).ne', div_self (g.side_pos i hj).ne', le_refl]
    · exact (g.tilt_y h jl hl).le
  have w : 0 < slope f i j := div_pos (g.side_pos _ hj) (g.top_pos ..)
  have z : 0 < slope f i l := div_pos (g.side_pos _ hl) (g.top_pos ..)
  apply (inv_lt_inv₀ w z).mp
  rw [g.recip_slope _ hj, g.recip_slope _ hl]
  exact add_lt_add_of_le_of_lt (add_le_add_right (one_div_le_one_div_of_le p v) 1
    |> fun h => by simpa only [one_div, add_comm] using h)
    (by simpa only [one_div] using one_div_lt_one_div_of_lt q (g.coord_y i jl hl))

theorem Green.upper_slope (g : Green f) (ht : 0 < t)
    (e : MatchShift (locate north s) (locate north u) t) :
    slope f s.i s.j = slope f u.i u.j := by
  have a := e.1
  have b := e.2.1
  simp only [g.table, pattern, X, Y, Z, ← linear_identity] at a b
  rw [slope, slope, b, a, mul_div_mul_left _ _ ht.ne']

theorem Green.upper_order (g : Green f) (ht : 0 < t)
    (e : MatchShift (locate north s) (locate north u) t)
    (h : s.i ≤ u.i) (left : s.i ≤ s.i.rev) (v : s ≠ u) :
    s.i < u.i ∧ u.j < s.j := by
  have d := g.upper_slope ht e
  rcases h.eq_or_lt with x|x
  · rw [← x] at d
    rcases lt_trichotomy s.j u.j with y|y|y
    · exact ((g.slope_y left y u.upper).ne d.symm).elim
    · have q : s = u := by cases s; cases u; simp_all only [Site.mk.injEq, and_self]
      contradiction
    · exact ((g.slope_y left y s.upper).ne d).elim
  refine ⟨x, ?_⟩
  have q := g.slope_falls x u.upper
  rw [← d] at q
  by_contra! z
  rcases z.eq_or_lt with y|y
  · rw [y] at q
    exact (lt_irrefl _ q)
  · exact (not_lt.mpr (g.slope_y left y u.upper).le q)

end Fault.Grid

/- Along a common first-two-probe ray, the smaller of two left-hand
cuts on an odd grid must have the smaller current scale. -/
namespace Fault.Grid
open Region Diagonal

variable {m : ℕ} {f : Field m (m + 1)} {i k : Row m} {j l t : Axis m}
  {s u : Site m} {r : ℝ}

private theorem step_inc (v : Row m → ℝ) {b : Axis m}
    (h : ∀ a : Fin m, a.succ.castSucc < b → v a.castSucc < v a.succ)
    (ik : i < k) (kb : k.succ ≤ b) : v i < v k := by
  induction k using Fin.induction with
  | zero => exact (not_lt.mpr (Fin.zero_le _) ik).elim
  | succ k ih =>
    have a := h k ((Fin.castSucc_lt_succ _).trans_le kb)
    rcases (show i ≤ k.castSucc from Nat.le_of_lt_succ ik).eq_or_lt with w|w
    · rwa [w]
    · exact (ih w (by rw [Fin.succ_castSucc]; exact (Fin.castSucc_lt_succ _).le.trans kb)).trans a

theorem Green.minus_inc (g : Green f) (ik : i < k) (h : k.succ ≤ j.rev) :
    minusField f i j < minusField f k j := by
  apply step_inc (fun a => minusField f a j) _ ik h
  intro a e
  exact sub_pos.mp (by rw [← W_inner g]; exact W_positive g e)

theorem Green.plus_inc (g : Green f) (ht : t.rev = t) (l : j ≤ t) (ik : i < k)
    (h : k.succ ≤ j) : plusField f i j < plusField f k j := by
  apply step_inc (fun a => plusField f a j) _ ik h
  intro a e
  exact sub_pos.mp (by rw [← S_inner g]; exact S_positive g ht e l)

theorem Green.plus_row (g : Green f) (i : Row m) (h : j < l) :
    plusField f i l < plusField f i j := by
  have a := g.decreases i h
  have b := g.decreases i.rev h
  have c := g.decreases i (Fin.rev_lt_rev.mpr h)
  simp only [plusField, top, side]
  linarith

theorem Green.upper_small (g : Green f) (ht : t.rev = t) (hr : 0 < r)
    (e : MatchShift (locate north s) (locate north u) r)
    (a : s.i < u.i) (b : u.i ≤ u.i.rev) : r < 1 := by
  have x := a.trans_le (b.trans (Fin.rev_le_rev.mpr a.le))
  have y := (g.upper_order hr e a.le x.le (fun d => a.ne (congrArg Site.i d))).2
  have h := e.1
  have w := e.2.1
  simp only [g.table, pattern, X, Y, Z, ← linear_identity] at h w
  have q : u.i.succ ≤ s.j.rev := by
    have v := s.upper
    rw [Fin.lt_def, Fin.val_rev] at v
    rw [Fin.le_def, Fin.val_rev] at b
    rw [Fin.le_def, Fin.val_succ, Fin.val_rev]
    omega
  rcases le_total s.j u.i.succ with c|c
  · have z := (g.minus_inc a q).trans_le (g.minus_row y.le (Fin.le_def.mp c))
    have p := g.minus_pos u.i u.j
    unfold minusField at z p
    rw [h, w, ← mul_sub] at z
    exact lt_of_mul_lt_mul_right (z.trans_eq (one_mul _).symm) p.le
  · have l : s.j ≤ t := by
      by_contra! d
      have k := Fin.rev_lt_rev.mpr d
      rw [ht] at k
      exact (lt_irrefl _ (d.trans (s.upper.trans k)))
    have z := (g.plus_inc ht l a c).trans (g.plus_row u.i y)
    have p := add_pos (g.top_pos u.i u.j) (g.side_pos u.i u.upper)
    unfold plusField at z
    rw [h, w, ← mul_add] at z
    exact lt_of_mul_lt_mul_right (z.trans_eq (one_mul _).symm) p.le

end Fault.Grid

/- Separate the factor sin(2x) before bounding the even modes.
At the nearest cut to the center that factor is small but nonzero. -/
namespace Fault.Square.Beam
open Real Grid Finset
variable {n k : ℕ} {x : ℝ}

def mode (n : ℕ) (v : ℝ) (k : ℕ) :=
  v * slope n k * (2 * tail n k (1 / 2) * mass₀ n k / (1 + tail n k 1))

def separated (x : ℝ) (k : ℕ) :=
  if k % 2 = 0 then ratio (2 * x) (k / 2) else 0

def isolate (n : ℕ) (x : ℝ) (k : ℕ) := mode n (separated x k) k

theorem separate_mode (z : 0 < sin (2 * x)) (k : ℕ) :
    last n x k - oddLast n x k = 2 * ratio x 2 * isolate n x k := by
  unfold oddLast last isolate mode separated sign
  split
  · rename_i h
    have t : (-1 : ℝ)^k = 1 := (even_iff_two_dvd.mpr (Nat.dvd_of_mod_eq_zero h)).neg_one_pow
    have b : ratio x 2 * ratio (2 * x) (k / 2) = ratio x k := by
      have v : ((k / 2 : ℕ) : ℝ) * (2 * x) = k * x := by
        rw [← mul_assoc, ← Nat.cast_ofNat (R := ℝ) (n := 2), ← Nat.cast_mul,
            Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero h)]
      simp only [ratio, Nat.cast_ofNat, v]
      rw [div_mul_div_comm, mul_comm (sin (2 * x)), mul_comm (sin x), div_mul_eq_div_div, mul_div_cancel_right₀ _ z.ne']
    rw [t]
    linear_combination -2 * slope n k * (2 * tail n k (1 / 2) * mass₀ n k / (1 + tail n k 1)) * b
  · rename_i h
    rw [(Nat.odd_iff.mpr (by omega : k % 2 = 1)).neg_one_pow]
    ring

theorem separate_sum (z : 0 < sin (2 * x)) (n : ℕ) :
    total n (last n x) - total n (oddLast n x) = 2 * ratio x 2 * total n (isolate n x) := by
  rw [total, total, total, series, series, series, ← sum_sub_distrib, mul_sum]
  exact sum_congr rfl fun _ _ => separate_mode z _

theorem sep_bound (z : 0 < sin (2 * x)) (k : ℕ) : |separated x k| ≤ k := by
  unfold separated
  split
  · exact (ratio_bound z _).trans (Nat.cast_le.mpr (Nat.div_le_self _ _))
  simp

theorem tailI (h : 51 ≤ n) (a : 1 ≤ k) (b : k < n) {x : ℝ} (l : 0 < sin (2 * x)) :
    |isolate n x k| ≤ cost k := by
  apply le_trans _ (from_center _)
  have t := tailpos n k (1 / 2)
  have o := tailpos n k 1
  have c := mass_pos a b
  have z := div_le_self (by positivity : 0 ≤ 2 * tail n k (1 / 2) * mass₀ n k)
    (le_add_of_nonneg_right o.le : 1 ≤ 1 + tail n k 1)
  have v := z.trans (mul_le_mul (mul_le_mul_of_nonneg_left (half_tail h a b)
    (show (0 : ℝ) ≤ 2 by norm_num)) (mass_bound a b) c.le (by positivity))
  rw [isolate, mode, abs_mul, abs_mul, abs_of_pos (show 0 < 2 * tail n k (1 / 2) * mass₀ n k / (1 + tail n k 1)
    by positivity)]
  refine (mul_le_mul (mul_le_mul (sep_bound l k) (slope_bound _ _)
    (abs_nonneg _) (by positivity)) v (by positivity) (by positivity)).trans ?_
  have e : (1 : ℝ) ≤ k := by exact_mod_cast a
  unfold centerCost
  linarith only [mul_le_mul_of_nonneg_left e (show 0 ≤ (k : ℝ)^2 * (5 / 11 : ℝ)^k by positivity),
    show 0 ≤ (k : ℝ)^2 * (5 / 11 : ℝ)^k by positivity]

end Fault.Square.Beam

/- A uniform bound for the last row and a lower bound after removing
the vanishing central sine. The inequalities use the Lean kernel. -/
namespace Fault.Enclose
open Real Square Square.Beam
variable {n k : ℕ} {x : ℝ}

def swing (k : ℕ) := interval (-(integer k)) (integer k)
def isolatedBox (k : ℕ) :=
  if k % 2 = 0 then if k = 2 then whole 1 else swing (k / 2) else whole 0
def amplitudeBox (u : Span) (k : ℕ) :=
  u * slopeBox k * quotient (whole 2 * expo k half * massBox k) (whole 1 + expo k (whole 1))
def wholeBox (k : ℕ) := amplitudeBox (swing k) k
def lowerBox (k : ℕ) := amplitudeBox (isolatedBox k) k

theorem swing_ok (p : 0 < sin x) (k : ℕ) : Covers (swing k) (ratio x k) :=
  between (lit k).neg (lit k) (abs_le.mp (ratio_bound p _)).1 (abs_le.mp (ratio_bound p _)).2

theorem isolated_ok (q : 0 < sin (2 * x)) (k : ℕ) :
    Covers (isolatedBox k) (separated x k) := by
  unfold isolatedBox separated
  split
  · split
    · subst k
      simpa [ratio, div_self q.ne'] using one
    exact swing_ok q _
  exact zero

theorem amplitude_ok {u : Span} {v : ℝ} (h : 150 ≤ n) (a : 1 ≤ k) (b : k ≤ 32)
    (c : Covers u v) : Covers (amplitudeBox u k) (mode n v k) := by
  have e := expo_ok h a b one (by norm_num) le_rfl
  have f := expo_ok h a b half_ok (by norm_num) (by norm_num)
  have w : Covers (whole 2) 2 := by simpa using point 2
  exact (c.mul (slope_ok h a b)).mul (((w.mul f).mul
    (mass_ok h a b)).div (one.add e) (by linarith only [tailpos n k 1]))

set_option maxRecDepth 60000
set_option maxHeartbeats 4000000

theorem amplitude_table : before (allTerms wholeBox) (band 13 13 4) ∧
    before (band 41 41 100) (allTerms lowerBox) := by decide +kernel

theorem amplitude_bounds (h : 150 ≤ n) (p : 0 < sin x) (q : 0 < sin (2 * x)) :
    total n (last n x) < 13 / 4 ∧ 41 / 100 < total n (isolate n x) := by
  have a : Covers (allTerms wholeBox) (total n (last n x)) :=
    complete h (fun _ l r => amplitude_ok h l r (swing_ok p _))
      (fun _ l r => tailL (by omega) l r p)
  have b : Covers (allTerms lowerBox) (total n (isolate n x)) :=
    complete h (fun _ l r => amplitude_ok h l r (isolated_ok q _))
      (fun _ l r => tailI (by omega) l r q)
  exact ⟨cmp amplitude_table.1 a (cover_band (by decide) (by norm_num) (by norm_num)),
    cmp amplitude_table.2 (cover_band (by decide) (by norm_num) (by norm_num)) b⟩

end Fault.Enclose

/- A relative separation of a cut and its reflection on the last
row above the middle. The lower bound retains the cut distance. -/
namespace Fault.Square.Beam
open Real Grid Rim
variable {m b : ℕ} {i : Row m} {g : Grid.Field m (m + 1)}

def spanX (i : Row m) : ℝ := ((m + 2 : ℕ) : ℝ) - 2 * (pos i : ℝ)

theorem span_pos (a : i < i.rev) : 1 ≤ spanX i := by
  rw [Fin.lt_def, Fin.val_rev] at a
  have e : (1 : ℝ) + 2 * (pos i : ℝ) ≤ ((m + 2 : ℕ) : ℝ) := by
    exact_mod_cast (show 1 + 2 * pos i ≤ m + 2 by unfold pos; omega)
  unfold spanX
  linarith

theorem phase_separate (a : i < i.rev) :
    0 < sin (2 * phi i) ∧ 2 * spanX i ≤ ((m + 2 : ℕ) : ℝ) * ratio (phi i) 2 := by
  have e := span_pos a
  have p := phase_pos (pos_pos i) (pos_le i)
  change 0 < phi i at p
  have h : (π / 2 - phi i) * 2 = spanX i * angle (m + 2) := by
    rw [spanX, sub_mul, sub_mul, full_phase (by omega : 0 < m + 2), phi, phase]
    ring
  have w : 0 < spanX i * angle (m + 2) :=
    mul_pos (by linarith) (angle_pos (by omega))
  have r := mul_le_sin (by linarith only [w, h] : 0 ≤ π / 2 - phi i) (by linarith only [p])
  rw [sin_pi_div_two_sub] at r
  have v := mul_le_mul_of_nonneg_left r (by positivity : (0 : ℝ) ≤ ((m + 2 : ℕ) : ℝ))
  have z : ((m + 2 : ℕ) : ℝ) * (2 / π * (π / 2 - phi i)) = spanX i := by
    rw [show 2 / π * (π / 2 - phi i) = ((π / 2 - phi i) * 2) / π by ring, h, angle]
    field_simp
    ring
  rw [z] at v
  refine ⟨sin_pos_of_pos_of_lt_pi (by linarith) (by linarith), ?_⟩
  rw [ratio, Nat.cast_ofNat, sin_two_mul, show 2 * sin (phi i) * cos (phi i) / sin (phi i) =
    2 * cos (phi i) by have := sine_phi i; field_simp; ring]
  linarith

theorem last_skew (hg : Green g) (p : Half m b) (hn : 150 ≤ m + 2) (a : i < i.rev) :
    spanX i * side g i (cap m b) <
      (2 * ((m + 2 : ℕ) : ℝ)) * (side g i (cap m b) - side g i.rev (cap m b)) := by
  obtain ⟨v, h⟩ := phase_separate a
  obtain ⟨l, r⟩ := Enclose.amplitude_bounds hn (sine_phi i) v
  have f := separate_sum v (m + 2)
  have u := span_pos a
  have s : spanX i * total (m + 2) (last (m + 2) (phi i)) <
      2 * ((m + 2 : ℕ) : ℝ) * (total (m + 2) (last (m + 2) (phi i)) -
      total (m + 2) (oddLast (m + 2) (phi i))) := by
    rw [f]
    linarith only [mul_lt_mul_of_pos_left l (show 0 < spanX i by linarith),
      mul_le_mul_of_nonneg_right h (show (0 : ℝ) ≤ 41 / 100 by norm_num),
      mul_lt_mul_of_pos_left r (show 0 < ((m + 2 : ℕ) : ℝ) * ratio (phi i) 2 by linarith), u]
  obtain ⟨x, y⟩ := to_last (m + 2) (phi i)
  rw [x, y, ← (last_theta p.order).2, sumH hg, sumK hg] at s
  apply lt_of_mul_lt_mul_left _ (mul_pos (by positivity : (0 : ℝ) < ((m + 2 : ℕ) : ℝ)) (factor_pos i)).le
  linarith only [s]

theorem skew (hg : Green g) (p : Half m b) (hn : 150 ≤ m + 2)
    (a : i < i.rev) {j : Axis m} (v : j < j.rev) :
    spanX i * side g i j <
      (2 * ((m + 2 : ℕ) : ℝ)) * (side g i j - side g i.rev j) := by
  have z := p.order
  have t := p.under (show b ≤ b from le_rfl)
  have e : j ≤ cap m b := by
    rw [Fin.lt_def, Fin.val_rev] at v
    rw [Fin.le_def, cap, ix_val (by omega : b ≤ m + 1)]
    omega
  rcases e.eq_or_lt with rfl|e
  · exact last_skew hg p hn a
  have w := Panel.side_minor_all hg a e t
  have r := last_skew hg p hn a
  apply lt_of_mul_lt_mul_right _ (hg.side_pos i t).le
  unfold cap at *
  linarith only [mul_lt_mul_of_pos_left w (by positivity : 0 < ((m + 2 : ℕ) : ℝ)),
    mul_lt_mul_of_pos_right r (hg.side_pos i v)]

theorem skew_slack (hg : Green g) (p : Half m b) (hn : 150 ≤ m + 2)
    (a : i < i.rev) {j : Axis m} (v : j < j.rev) :
    slack m * side g i j < side g i j - side g i.rev j := by
  have w := skew hg p hn a v
  have d := mul_le_mul_of_nonneg_right (span_pos a) (hg.side_pos i v).le
  have z := (hg.side_gt v).mpr a
  have h : (42 : ℝ) ≤ ((m + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 42 ≤ m + 2)
  rw [slack, div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
  linarith only [w, d, mul_le_mul_of_nonneg_right h
    (mul_nonneg (by positivity : (0 : ℝ) ≤ ((m + 2 : ℕ) : ℝ)) (sub_nonneg.mpr z.le))]

theorem shift_slack (hg : Green g) (p : Half m b) (hn : 150 ≤ m + 2) (s : Site m) :
    0 < strike g s.i s.j.rev ∧ strike g s.i s.j.rev < slack m * Z g s := by
  refine ⟨hg.pulse_positive p.axis _ s.upper, ?_⟩
  apply Rim.perturb hg p.axis (axis_ratios hg p hn).1
  have z := p.order
  rw [Fin.le_def, ix_val (by omega : b + 1 ≤ m + 1)]
  exact (s.bounded p).trans (by omega)

end Fault.Square.Beam

/- A lower horizontal and a right vertical can only meet with their
transposed cut indices strictly on the same side of the center. -/
namespace Fault.Grid
open Region Square.Beam
variable {m b : ℕ} {s u : Site m} {t : ℝ} {f : Field m (m + 1)}

def SameHalf (s u : Site m) : Prop :=
  s.i < s.i.rev ∧ u.i < u.i.rev ∨ s.i.rev < s.i ∧ u.i.rev < u.i

theorem half_cases (p : Half m b) (i : Row m) : i < i.rev ∨ i.rev < i := by
  have e := p.order
  simp only [Fin.lt_def, Fin.val_rev]
  omega

theorem Green.southeast (g : Green f) (p : Half m b)
    (h : MatchShift (locate south s) (locate east u) t) :
    Z f s = t * X f u ∧ X f s = t * Z f u ∧
    t * (X f u - Y f u) - (X f s - Y f s) =
      strike f s.i s.j.rev + t * strike f u.i u.j.rev := by
  simp only [MatchShift, g.table, pattern, g.south_extra p, g.east_extra p.axis] at h
  obtain ⟨a, c, d⟩ := h
  refine ⟨a, c, ?_⟩
  unfold bottomPerturb at d
  unfold Y at *
  linarith only [a, c, d]

theorem Green.se_gap (g : Green f) (p : Half m b) (hn : 150 ≤ m + 2) (ht : 0 < t)
    (h : MatchShift (locate south s) (locate east u) t) :
    0 < t * (X f u - Y f u) - (X f s - Y f s) ∧
    t * (X f u - Y f u) - (X f s - Y f s) < slack m * (Z f s + X f s) := by
  obtain ⟨_, c, d⟩ := g.southeast p h
  obtain ⟨a, b⟩ := shift_slack g p hn s
  obtain ⟨e, k⟩ := shift_slack g p hn u
  rw [d, c]
  exact ⟨add_pos a (mul_pos ht e), by linarith only [b, mul_lt_mul_of_pos_left k ht]⟩

theorem Green.se_same (g : Green f) (p : Half m b) (hn : 150 ≤ m + 2) (ht : 0 < t)
    (h : MatchShift (locate south s) (locate east u) t) : SameHalf s u := by
  obtain ⟨l, r⟩ := g.se_gap p hn ht h
  have a := (g.southeast p h).1
  rcases half_cases p s.i with x|x <;> rcases half_cases p u.i with y|y
  · exact .inl ⟨x, y⟩
  · have v := (g.side_gt (i := u.i.rev) u.upper).mpr (by simpa using y)
    rw [Fin.rev_rev] at v
    exact ((not_le_of_gt (sub_pos.mp l)) (le_trans (mul_nonpos_of_nonneg_of_nonpos ht.le
      (sub_nonpos.mpr v.le)) (sub_nonneg.mpr ((g.side_gt s.upper).mpr x).le))).elim
  · have w := skew_slack (i := s.i.rev) g p hn (by simpa using x) s.upper
    have q := skew_slack g p hn y u.upper
    have v := (g.side_gt (i := s.i.rev) s.upper).mpr (by simpa using x)
    rw [Fin.rev_rev] at w v
    have d := mul_lt_mul_of_pos_left v (show 0 < slack m by unfold slack; positivity)
    rw [a] at r
    unfold X Y at r
    linarith only [r, d, w, mul_lt_mul_of_pos_left q ht]
  exact .inr ⟨x, y⟩

/- The normalized imbalance is monotone in both folded coordinates. -/

def bias (f : Field m (m + 1)) (s : Site m) := (X f s - Y f s) / (X f s + Z f s)

def twinSite (s : Site m) : Site m := ⟨s.i.rev, s.j, s.upper⟩

theorem Green.tilt_ordered (g : Green f) (a : s.i < s.i.rev) (x : s.i ≤ u.i)
    (y : s.j ≤ u.j) : X f u * Y f s ≤ X f s * Y f u := by
  have h : tilt f u.i u.j ≤ tilt f s.i s.j := by
    apply le_trans (b := tilt f s.i u.j)
    · rcases x.eq_or_lt with l|l
      · rw [l]
      exact (g.tilt_x l u.upper).le
    rcases y.eq_or_lt with l|l
    · rw [l]
    exact (g.tilt_y a l u.upper).le
  exact (div_le_div_iff₀ (g.side_pos _ u.upper) (g.side_pos _ s.upper)).mp h

theorem Green.coord_ordered (g : Green f) (x : s.i ≤ u.i) (y : s.j ≤ u.j) :
    X f u * Z f s ≤ X f s * Z f u :=
  (div_le_div_iff₀ (g.bottom_pos ..) (g.bottom_pos ..)).mp
    ((Rim.coord_xle g x u.upper).trans (Rim.coord_yle g _ y u.upper))

theorem Green.bias_order (g : Green f) (a : s.i < s.i.rev) (x : s.i ≤ u.i)
    (y : s.j ≤ u.j) : bias f u ≤ bias f s := by
  have t := g.tilt_ordered a x y
  have z := g.coord_ordered x y
  have w : 0 < X f s := g.side_pos _ s.upper
  have h : 0 < X f u := g.side_pos _ u.upper
  have l : 0 < Z f s := g.bottom_pos ..
  have r : 0 < Z f u := g.bottom_pos ..
  have d : 0 < X f s - Y f s := sub_pos.mpr ((g.side_gt s.upper).mpr a)
  apply (div_le_div_iff₀ (add_pos h r) (add_pos w l)).mpr
  apply le_of_mul_le_mul_left _ w
  linarith only [mul_le_mul_of_nonneg_left z d.le, mul_le_mul_of_nonneg_left t (add_pos w l).le]

theorem Green.bias_increase (g : Green f) (p : Half m b) (hn : 150 ≤ m + 2) (ht : 0 < t)
    (h : MatchShift (locate south s) (locate east u) t) :
    bias f s < bias f u ∧ bias f u - bias f s < slack m := by
  obtain ⟨l, r⟩ := g.se_gap p hn ht h
  obtain ⟨a, c, _⟩ := g.southeast p h
  have pos : 0 < X f s + Z f s := add_pos (g.side_pos _ s.upper) (g.bottom_pos ..)
  have w : bias f u - bias f s = (t * (X f u - Y f u) - (X f s - Y f s)) / (X f s + Z f s) := by
    rw [sub_div, show X f s + Z f s = t * (X f u + Z f u) by rw [a, c, mul_add, add_comm],
      mul_div_mul_left _ _ ht.ne', ← show X f s + Z f s = t * (X f u + Z f u) by rw [a, c, mul_add, add_comm]]
    rfl
  rw [add_comm (Z f s)] at r
  exact ⟨sub_pos.mp (w.symm ▸ (div_pos l pos)), w.trans_lt ((div_lt_iff₀ pos).mpr r)⟩

theorem Green.bias_twin (g : Green f) (v : bias f s < bias f u) :
    bias f (twinSite u) < bias f (twinSite s) := by
  have a (r : Site m) : 0 < X f r + Z f r := add_pos (g.side_pos _ r.upper) (g.bottom_pos ..)
  have b (r : Site m) : 0 < Y f r + Z f r := add_pos (g.side_pos _ r.upper) (g.bottom_pos ..)
  have h := (div_lt_div_iff₀ (a s) (a u)).mp v
  have e (r : Site m) : bias f (twinSite r) = (Y f r - X f r) / (Y f r + Z f r) := by
    simp only [bias, twinSite, X, Y, Z, Fin.rev_rev, bottom_rev]
  rw [e, e, div_lt_div_iff₀ (b u) (b s)]
  linarith only [h]

/- Extra room in the estimate gives a shrinking interval around equal
first and second readings for a pair ordered in both left coordinates. -/

theorem Green.left_strip (g : Green f) (p : Half m b) (hn : 150 ≤ m + 2) (ht : 0 < t)
    (h : MatchShift (locate south s) (locate east u) t)
    (a : u.i < u.i.rev) (x : u.i ≤ s.i) (y : u.j ≤ s.j) :
    X f s ≤ Z f s ∧ ((m + 2 : ℕ) : ℝ) * spanX u.i * (Z f s - X f s) <
      42 * (Z f s + X f s) := by
  obtain ⟨l, r, _⟩ := g.southeast p h
  have c := g.coord_ordered x y
  have d := g.tilt_ordered a x y
  have q : 0 < X f s := g.side_pos _ s.upper
  have z : 0 < Z f s := g.bottom_pos ..
  have w : 0 < X f u := g.side_pos _ u.upper
  have xs : X f s ≤ Z f s := by
    have e : X f s * X f s ≤ Z f s * Z f s := by
      linarith only [mul_le_mul_of_nonneg_left c ht.le, congrArg (X f s * ·) r, congrArg (Z f s * ·) l]
    nlinarith only [e, q, z]
  refine ⟨xs, ?_⟩
  let n := ((m + 2 : ℕ) : ℝ)
  have np : 0 < n := by unfold n; positivity
  let D := t * (X f u - Y f u) - (X f s - Y f s)
  have bnd : D * n^2 < 21 * (Z f s + X f s) := by
    have v := (g.se_gap p hn ht h).2
    rwa [slack, div_mul_eq_mul_div, lt_div_iff₀ (by positivity)] at v
  have d₁ : (Z f s - X f s) * (X f u - Y f u) ≤ D * X f u := by
    unfold D
    rw [l]
    linarith only [d]
  have k : spanX u.i * X f u < 2 * n * (X f u - Y f u) := skew g p hn a u.upper
  have a₁ : spanX u.i * (Z f s - X f s) ≤ 2 * n * D := by
    apply le_of_mul_le_mul_right _ w
    linarith only [mul_le_mul_of_nonneg_right k.le (sub_nonneg.mpr xs),
      mul_le_mul_of_nonneg_left d₁ (mul_pos (by norm_num : (0 : ℝ) < 2) np).le]
  change n * _ * _ < _
  linarith only [mul_le_mul_of_nonneg_left a₁ np.le, bnd]

def PairedOrder (s u : Site m) : Prop :=
  (s.i < s.i.rev ∧ u.i < u.i.rev ∧ (u.i < s.i ∨ u.j < s.j)) ∨
  (s.i.rev < s.i ∧ u.i.rev < u.i ∧ (u.i < s.i ∨ s.j < u.j))

theorem Green.se_order (g : Green f) (p : Half m b) (hn : 150 ≤ m + 2) (ht : 0 < t)
    (h : MatchShift (locate south s) (locate east u) t) : PairedOrder s u := by
  have d := (g.bias_increase p hn ht h).1
  rcases g.se_same p hn ht h with ⟨a, b⟩|⟨a, b⟩
  · refine .inl ⟨a, b, ?_⟩
    by_contra! q
    exact not_le_of_gt d (g.bias_order a q.1 q.2)
  refine .inr ⟨a, b, ?_⟩
  by_contra! q
  apply not_le_of_gt (g.bias_twin d)
  exact g.bias_order (by simpa [twinSite] using b) (Fin.rev_le_rev.mpr q.1) q.2

end Fault.Grid

/- All odd orders, with vertical positions measured after transposition. -/
namespace Fault.Grid
open Region Square.Beam
variable {m : ℕ} {s u : Site m} {t : ℝ}

private theorem se_large (ho : m % 2 = 1) (ht : 0 < t)
    (e : MatchShift (locate south s) (locate east u) t) : 150 ≤ m + 2 := by
  by_contra! w
  have z := (odd_reduction (by omega : (m + 2) % 2 ≠ 0)).mp (through150 w.le)
    _ _ t (locate_off ..) (locate_off ..) ht e
  have x := locate_region _ _ _ _ z
  contradiction

theorem southeast_order (ho : m % 2 = 1) (ht : 0 < t)
    (e : MatchShift (locate south s) (locate east u) t) : PairedOrder s u := by
  have z := se_large ho ht e
  obtain ⟨f, g⟩ := green_exists m
  exact g.se_order (b := m / 2) ⟨by omega, by omega⟩ z ht e

theorem southeast_strip (ho : m % 2 = 1) (ht : 0 < t)
    (e : MatchShift (locate south s) (locate east u) t) (l : OddLabel (locate south s))
    (a : u.i < u.i.rev) (x : u.i ≤ s.i) (y : u.j ≤ s.j) :
    l.b ≤ l.a ∧ ((m + 2 : ℕ) : ℤ) * (((m + 2 : ℕ) : ℤ) - 2 * ((u.i.val : ℤ) + 1)) * (l.a - l.b) <
      42 * (l.a + l.b) := by
  have z := se_large ho ht e
  obtain ⟨f, g⟩ := green_exists m
  obtain ⟨q, w⟩ := g.left_strip (b := m / 2) ⟨by omega, by omega⟩ z ht e a x y
  have h := l.first
  have k := l.second
  simp only [g.table, pattern] at h k
  rw [k, h] at q w
  refine ⟨by exact_mod_cast (le_of_mul_le_mul_left q l.pos), ?_⟩
  have v : ((m + 2 : ℕ) : ℝ) * (((m + 2 : ℕ) : ℝ) - 2 * ((u.i.val : ℝ) + 1)) *
      ((l.a : ℝ) - l.b) < 42 * ((l.a : ℝ) + l.b) := by
    apply lt_of_mul_lt_mul_left _ l.pos.le
    unfold spanX Square.pos at w
    push_cast at w ⊢
    linarith only [w]
  exact_mod_cast v

end Fault.Grid
