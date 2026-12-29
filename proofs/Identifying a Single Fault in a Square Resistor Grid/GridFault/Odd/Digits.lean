import GridFault.Odd.Sequences
import GridFault.Odd.Vertical

/-!
# Residue classes for low columns
-/

noncomputable section

/- The two current ratios cannot have identical binary digits when the third current is used to
normalize them. -/
namespace Fault.Arithmetic.Slice
open Q2 Finset

variable {m : ℕ}

def clash (a b c : ℤ) := 2 ∣ c ∧ ¬ (4 ∣ a ∧ 4 ∣ b) ∧ ¬ (4 ∣ a - c ∧ 4 ∣ b - c)

def test (m i l j : ℕ) : Prop :=
  let a := residue m false (i + 1) j
  let b := residue m false (l + 1) j
  let c := residue m true (l + 1) j
  let d := residue m true (i + 1) j
  let s := residue m true l j + residue m true (l + 2) j
  clash (c - a) (c + d) (c + b + (2 * c - s))

theorem all_tests : ∀ i l : Fin 8, ∀ j : Fin 4, (i.val + l.val) % 2 = 1 →
    test (i.val + l.val) i.val l.val j.val := by
  unfold test clash
  decide +kernel

theorem residue_period {n x y j k : ℕ} (b : Bool) (h : m % 8 = n % 8) (l : x % 8 = y % 8)
    (r : j % 4 = k % 4) : residue m b x j = residue n b y k := by
  rw [residue, residue, line4, line4, ← band_period ((m + 2) / 2) x,
    ← band_period ((n + 2) / 2) y, show (m + 2) / 2 % 4 = (n + 2) / 2 % 4 by omega, l]
  unfold wave phase
  rw [show x % 4 = y % 4 by omega, r]

theorem verifies {i l j : ℕ} (ho : (m + 2) % 2 = 1) (e : i + l = m) : test m i l j := by
  have a := all_tests ⟨i % 8, by omega⟩ ⟨l % 8, by omega⟩ ⟨j % 4, by omega⟩ (by dsimp; omega)
  dsimp only [test] at a ⊢
  have t (b : Bool) {x y} (p : x % 8 = y % 8) :
      residue m b x j = residue (i % 8 + l % 8) b y (j % 4) :=
    residue_period b (by omega) p (by omega)
  rw [t false (x := i + 1) (y := i % 8 + 1) (by omega), t false (x := l + 1) (y := l % 8 + 1) (by omega),
    t true (x := l + 1) (y := l % 8 + 1) (by omega), t true (x := i + 1) (y := i % 8 + 1) (by omega),
    t true (x := l) (y := l % 8) (by omega), t true (x := l + 2) (y := l % 8 + 2) (by omega)]
  exact a

end Fault.Arithmetic.Slice

/- Reading the three vertical currents in the upper triangle of the folded domain. -/
namespace Fault.Arithmetic.Slice
open Q2 hiding B C

open Grid Region
variable {m : ℕ} {g : Field m (m + 1)} {i : Row m} {j : Axis m}

def separated4 (e : Edge m) : Prop :=
  ∃ a b c, Modulo 2 2 (size m * flow (A m, B m) e) a ∧
    Modulo 2 2 (size m * flow (A m, C m) e) b ∧
    Modulo 2 2 (size m * flow (E m, D m) e) c ∧ clash a b c

theorem at_right (hg : Green g) (ho : (m + 2) % 2 = 1) (hn : 5 < m + 2)
    (s : j.val + 2 ≤ i.val) (t : j.val + 3 ≤ i.rev.val) :
    separated4 (.inr (i, j.rev)) := by
  have f : i.val + i.rev.val = m := by rw [Fin.val_rev]; omega
  have o : i ≠ 0 := by rw [Ne, Fin.ext_iff, Fin.val_zero]; omega
  have k : i ≠ Fin.last m := by rw [Ne, Fin.ext_iff, Fin.val_last]; omega
  have e : (prev i).rev.val = i.rev.val + 1 := by rw [Fin.val_rev, Fin.val_rev, Rim.left_val]; omega
  have r : (next i).rev.val = i.rev.val - 1 := by
    rw [Fin.val_rev, Fin.val_rev, Rim.right_val, if_pos (by omega)]; omega
  have a := spread hg ho hn false s
  have b := spread hg ho hn false (j := j) (i := i.rev) (by omega)
  have c := spread hg ho hn true (j := j) (i := i.rev) (by omega)
  have d := spread hg ho hn true s
  have v := spread hg ho hn true (j := j) (i := (prev i).rev) (by omega)
  have w := spread hg ho hn true (j := j) (i := (next i).rev) (by omega)
  rw [show (next i).rev.val + 1 = i.rev.val by omega] at w
  rw [e] at v
  simp only [toward, Bool.false_eq_true, if_false, if_true, flipX, flipY, Fin.rev_rev] at a b c d v w
  refine ⟨_, _, _, ?_, ?_, ?_, verifies (j := j.val) ho f⟩
  · rw [flow_transpose]
    change Modulo 2 2 (size m * flow (A m, C m) (.inl (i, j.rev))) _
    rw [hg.AC, side, Fin.rev_rev, mul_sub]
    exact c.sub a
  · rw [flow_transpose]
    change Modulo 2 2 (size m * flow (A m, B m) (.inl (i, j.rev))) _
    rw [hg.AB, top, mul_add]
    exact c.add d
  have z := hg i j.rev
  change strike g i j.rev + liftY g i j.rev = _ at z
  simp only [mass, Ne.symm o, false_and, if_false, strike, line, true_and, o, k, add_zero] at z
  rw [hg.EDv, Fin.rev_rev, show liftY g i j.rev = -(2 * g i j.rev - (g (next i) j.rev + g (prev i) j.rev))
    by linarith only [z]]
  convert triplet c b (w.add v) using 1
  ring

/- At the three remaining near west sites the third current is a unit after the common rescaling. -/

def equal2 (e : Edge m) :=
  ∃ r : ℤ, (r = 0 ∨ r = 1) ∧ Modulo 2 1 (8 * size m * flow (A m, B m) e) r ∧
    Modulo 2 1 (8 * size m * flow (A m, C m) e) r ∧
    Modulo 2 1 (8 * size m * flow (E m, D m) e) 1

theorem at_left (hg : Green g) (ho : (m + 2) % 2 = 1) (hm : 10 ≤ m)
    (hj : 1 ≤ j.val) (hx : j.val ≤ 3) :
    equal2 (.inr (0, j)) := by
  have p : (Fin.rev (0 : Row m)).val = m := by rw [Fin.rev_zero, Fin.val_last]
  have q : j.rev.val = m + 1 - j.val := by rw [Fin.val_rev]; omega
  have u : (0 : Row m).val = 0 := rfl
  have v : (next (0 : Row m)).val = 1 := by rw [Rim.right_val, Fin.val_zero, if_pos (by omega)]
  have a := row_digit hg ho (by omega) 0 j hj (by omega)
  have b := row_digit hg ho (by omega) (Fin.rev 0) j.rev (by omega) (by omega)
  have c := row_digit hg ho (by omega) 0 j.rev (by omega) (by omega)
  have d := row_digit hg ho (by omega) (Fin.rev 0) j hj (by omega)
  have w := row_digit hg ho (by omega) (next 0) j hj (by omega)
  rw [if_neg (by omega)] at c d
  rw [if_pos (by omega)] at w
  let r : ℤ := if j.val ≤ 2 then 1 else 0
  have a₀ : Modulo 2 1 (8 * size m * g 0 j) r := by
    convert a using 1
    unfold r
    split_ifs <;> omega
  have b₀ : Modulo 2 1 (8 * size m * g (Fin.rev 0) j.rev) r := by
    convert b using 1
    unfold r
    split_ifs <;> omega
  refine ⟨r, by unfold r; split <;> simp, ?_, ?_, ?_⟩
  · rw [flow_transpose]
    change Modulo 2 1 (8 * size m * flow (A m, C m) (.inl (0, j))) r
    rw [hg.AC, side, mul_sub]
    simpa only [sub_zero] using a₀.sub c
  · rw [flow_transpose]
    change Modulo 2 1 (8 * size m * flow (A m, B m) (.inl (0, j))) r
    rw [hg.AB, top, mul_add]
    simpa only [add_zero] using a₀.add d
  have z := hg 0 j
  change strike g 0 j + liftY g 0 j = _ at z
  have o : (0 : Row m) ≠ Fin.last m := by rw [Ne, Fin.ext_iff, Fin.val_last, Fin.val_zero]; omega
  have k : (0 : Axis m) ≠ j := by rw [Ne, Fin.ext_iff, Fin.val_zero]; omega
  simp only [mass, k, and_false, if_false, strike, line, true_and, eq_self_iff_true, if_true,
    o, add_zero, prev_zero] at z
  rw [hg.EDv, show liftY g 0 j = -(2 * g 0 j - g (next 0) j) by linarith only [z]]
  have t := (a₀.add b₀).add ((a₀.add a₀).sub w)
  convert t.changeInt (s := 1) (by norm_num; omega) using 1
  ring

/- Four rows around the main diagonal have an odd first current and even third current on the right. -/

theorem cross_scale {e f : Edge m} {t : ℝ} (_h : MatchShift e f t) :
    ∀ P : Port (Node m), |flow P e| = t * |flow P f| →
    |8 * size m * flow P e| = (8 * t) * |size m * flow P f| := by
  intro P l
  rw [abs_mul, abs_mul, abs_mul, l, abs_of_pos (by norm_num : (0 : ℝ) < 8)]
  ring

theorem exclude_center {e f : Edge m} {t : ℝ} (h : MatchShift e f t) (w : equal2 e)
    (r : separated4 f) : False := by
  obtain ⟨l, b, u, v, z⟩ := w
  obtain ⟨a, c, d, p, q, g, i, j, k⟩ := r
  have x := project_digit u z p g i (cross_scale h _ h.1) (cross_scale h _ h.2.2)
  have y := project_digit v z q g i (cross_scale h _ h.2.1) (cross_scale h _ h.2.2)
  rcases b with rfl|rfl
  · exact j ⟨by simpa using x, by simpa using y⟩
  exact k ⟨by simpa using x, by simpa using y⟩

theorem full_strip (hg : Green g) (ho : (m + 2) % 2 = 1) (hm : 10 ≤ m) (hj : 0 < j.val)
    (a : j.val ≤ i.val + 2) (b : i.val < j.val + 2) (d : j.val + 3 ≤ i.rev.val) :
    Modulo 2 1 (8 * size m * flow (A m, B m) (.inr (i, j.rev))) 1 ∧
    Modulo 2 1 (8 * size m * flow (E m, D m) (.inr (i, j.rev))) 0 := by
  have p : i.rev.val = m - i.val := by rw [Fin.val_rev]; omega
  have q : j.rev.val = m + 1 - j.val := by rw [Fin.val_rev]; omega
  have x := row_digit hg ho (by omega) i j hj (by omega)
  have y := row_digit hg ho (by omega) i j.rev (by omega) (by omega)
  have z := row_digit hg ho (by omega) i.rev j hj (by omega)
  rw [if_pos (by omega)] at x
  rw [if_neg (by omega)] at y z
  constructor
  · rw [flow_transpose]
    change Modulo 2 1 (8 * size m * flow (A m, C m) (.inl (i, j.rev))) 1
    rw [hg.AC, side, Fin.rev_rev, mul_sub]
    exact (y.sub x).changeInt (by decide)
  have l : (prev i).val = i.val - 1 := Rim.left_val i
  have r : (next i).val = i.val + 1 := by rw [Rim.right_val, if_pos (by omega)]
  have g₁ := row_digit hg ho (by omega) (prev i) j.rev (by omega) (by omega)
  have g₂ := row_digit hg ho (by omega) (next i) j.rev (by omega) (by omega)
  rw [if_neg (by omega)] at g₁ g₂
  have e := hg i j.rev
  have o : i ≠ Fin.last m := by rw [Ne, Fin.ext_iff, Fin.val_last]; omega
  have t : (0 : Axis m) ≠ j.rev := by rw [Ne, Fin.ext_iff, Fin.val_zero]; omega
  change strike g i j.rev + liftY g i j.rev = _ at e
  simp only [strike, line, mass, t, and_false, if_false, true_and, o, add_zero] at e
  have s : Modulo 2 1 (8 * size m * (if i = 0 then g i j.rev else 0)) 0 := by
    split
    · exact y
    rw [mul_zero]; exact Modulo.zero _ _
  rw [hg.EDv, Fin.rev_rev]
  convert (y.add z).add (((y.sub g₁).add (y.sub g₂)).add s) using 1
  linear_combination -(8 * size m) * e

/- Exclusion at all upper-triangle positions, together with the four neighboring diagonals. -/

theorem odd_v_even {a b c d t : ℝ} (_ht : 0 < t) (h : |a|= t * |b|) (r : |c|= t * |d|)
    (q : Regular 2 a) (u : Modulo 2 1 b 1) (v : Modulo 2 1 c 1) (z : Modulo 2 1 d 0) :
    False := by
  have e := reg_ratio q u h
  obtain ⟨x, p, f⟩ := sign_mod z
  have g : Modulo 2 1 |c| 0 := ⟨_, e.mul p, by rw [r, f]; norm_num; ring⟩
  exact (by decide : ¬(2 : ℤ)^1 ∣ 1 - 0) ((sign_mod v).unique g)

theorem exclude_triangle (ho : m % 2 = 1) (hm : 10 ≤ m)
    {s u : Site m} (x : s.i.val = 0) (j : 1 ≤ s.j.val) (k : s.j.val ≤ 3)
    (a : u.j.val ≤ u.i.val + 2) (b : u.j.val + 3 ≤ u.i.rev.val) (d : u.j.val = 0 → 2 ≤ u.i.val)
    {t : ℝ} (ht : 0 < t) (h : MatchShift (locate west s) (locate east u) t) : False := by
  obtain ⟨g, hg⟩ := green_exists m
  have q : (m + 2) % 2 = 1 := by omega
  have r : equal2 (locate west s) := by
    rw [locate, show s.i = 0 from Fin.ext x]
    exact at_left hg q hm j k
  rcases le_or_gt (u.j.val + 2) u.i.val with l|l
  · exact exclude_center h r (at_right hg q (by omega) l b)
  obtain ⟨_, _, vx, _, vz⟩ := r
  obtain ⟨f, g⟩ := full_strip hg q hm (by omega) a l b
  have o : ∀ P : Port (Node m), |flow P (locate west s)| = t * |flow P (locate east u)| →
      |8 * size m * flow P (locate west s)| = t * |8 * size m * flow P (locate east u)| := by
    intro P e
    simp only [abs_mul, e]
    ring
  exact odd_v_even ht (o _ h.1) (o _ h.2.2) vx.regular f vz g

end Fault.Arithmetic.Slice

/- Parity in the upper triangle and four adjacent diagonals leaves just the fourth and fifth offsets. -/
namespace Fault.Grid.Panel
open Rim

variable {m n k : ℕ}

noncomputable section
open Region Square.Beam
variable {g : Field m (m + 1)} {s u : Site m} {t : ℝ}

theorem clear_reflection (hg : Green g) (p : Half m k) (h : 150 ≤ m + 2)
    (a : 9 / 10 < coord g u.i u.j) (b : side g u.i.rev u.j < 3 / 2 * side g u.i u.j) :
    u.j.val + 3 ≤ u.i.rev.val := by
  by_contra! v
  obtain ⟨_, _, up, _, _⟩ := row_order h
  have d : (markCut m).val = (3 * (m + 2) + 7) / 8 - 1 := ix_val (by omega)
  have e : u.i.val + u.i.rev.val = m := by rw [Fin.val_rev]; omega
  have o : u.j.val < m + 1 - u.j.val := by
    have r := Fin.lt_def.mp u.upper
    rw [Fin.val_rev] at r
    omega
  obtain ⟨x, y⟩ := marked_point hg h
  have cut : markCut m ≤ u.i := Fin.le_def.mpr (by omega)
  have j : u.j < outerRow m := by
    by_contra! z
    exact (not_le.mpr a) (((coord_yle hg u.i z u.upper).trans
      (coord_xle hg cut up)).trans x.le)
  have z : u.i.rev ≤ markCut m := by
    have r : (outerRow m).val = 7 * (m + 2) / 20 := ix_val (by omega)
    have q := Fin.lt_def.mp j
    exact Fin.le_def.mpr (by omega)
  have q : markCut m < (markCut m).rev := by rw [Fin.lt_def, Fin.val_rev]; omega
  have l : u.i.rev < u.i.rev.rev := z.trans_lt (q.trans_le (Fin.rev_le_rev.mpr z))
  have c : 2 / 3 * side g u.i.rev u.j < side g u.i.rev.rev u.j := by
    rw [Fin.rev_rev]; linarith only [b]
  have r := (ratio_at hg _ _).mpr (ratio_rise hg p.axis l up j.le c)
  have f := (ratio_at hg (markCut m) (outerRow m) (c := 2 / 3)).mp
    ((mul_le_mul_of_nonneg_left (coord_xle hg z up) (by norm_num : (0 : ℝ) ≤ 2 / 3)).trans_lt
      (r.trans_le (coord_xle hg (Fin.rev_le_rev.mpr z) up)))
  linarith only [y, f]

theorem vertical_two (ho : m % 2 = 1) (hn : 150 ≤ m + 2) (ht : 0 < t) (hs : s ≠ home m)
    (h : MatchShift (locate west s) (locate east u) t) :
    s.i.val = 0 ∧ (s.j.val = 4 ∨ s.j.val = 5) ∧ u.i.val + 2 < u.j.val := by
  obtain ⟨a, b, c⟩ := vertical_five ho hn ht hs h
  have z := vertical_zone ho hn ht hs h
  by_cases e : s.j.val ≤ 3
  · obtain ⟨g, hg⟩ := green_exists m
    have p : Half m (m / 2) := ⟨by omega, by omega⟩
    obtain ⟨x, y⟩ := right_bounds hg p hn ht hs e h
    have t := clear_reflection hg p hn x y
    obtain ⟨_, l, _, r, o⟩ := row_order hn
    have k := (transfer hg p ht h).2.2.2
    have u₂ : 2 ≤ u.i.val := by
      by_contra! w
      have d : (firstCut m).val = (m + 2 + 2) / 3 - 2 := ix_val (by unfold splitAt; omega)
      have g₀ := z.mp e
      have q : u.j ≤ innerRow m := Fin.le_def.mpr (by omega)
      have q' : u.i ≤ firstCut m := Fin.le_def.mpr (by omega)
      exact (not_le.mpr k) ((inner_ratio hg hn).le.trans
        ((coord_yle hg _ q l).trans (coord_xle hg q' u.upper)))
    have g₀ := z.mp e
    exact (Arithmetic.Slice.exclude_triangle ho (by omega) a b e (by omega) t
      (fun _ => u₂) ht h).elim
  omega

end
end Fault.Grid.Panel

/- The second inverse moment on the Dirichlet path with odd exterior size. -/
namespace Fault.Arithmetic.Slice
open Q2 Finset

open Grid
variable {m : ℕ} {x : Mat m}

def second (n i : ℕ) : ℤ :=
  if i % 4 = 1 then ↑(n / 2) - ↑(i / 2) else if i % 4 = 3 then ↑(i / 2) - ↑(n / 2) else 0

theorem second_step (n i : ℕ) : second n i + second n (i + 2) = wave (i + 1) := by
  unfold second wave
  split_ifs <;> omega

theorem second_end (n : ℕ) : second n n = 0 := by unfold second; split_ifs <;> omega

theorem invert_second (h : (m + 2) % 2 = 1) (e : key m * x = 1) :
    act (x^2) (tip m) = stencil m (second (m + 2)) := by
  have a : act (key m) (stencil m (second (m + 2))) = stencil m wave := by
    ext i
    rw [neighbors (second (m + 2)) (second_end (m + 2))]
    have t := congrArg (fun v : ℤ => (v : ℝ)) (second_step (m + 2) i.val)
    dsimp only at t
    push_cast at t
    simp only [stencil, t, show second (m + 2) 0 = 0 by simp [second], Int.cast_zero, ite_self, sub_zero]
  rw [sq, act_mul, invert_one h e, ← a, ← act_mul, mul_comm, e, act_one]

end Fault.Arithmetic.Slice

/- Six bits of the end-column transfer and three of the correction. -/
namespace Fault.Arithmetic.Slice
open Q2 Finset

variable {m n : ℕ} {K : Op m} {w x b l a : Cen K} {f : Point K}

def ap6 (x : Cen K) := 48 * x^4 + 208 * x^3 + 36 * x^2 + 6 * x + 1
def short6 (x : Cen K) := 4 * x^2 + 4 * x + 1

set_option maxRecDepth 7000 in
set_option maxHeartbeats 3100000 in
theorem six_body (rx : RC x) (rw' : RC w) (rb : RC b)
    (ww : (1 - (2 * x)^2) * w = 1) (hn : (n : Cen K)^2 = 1 + 8 * b) :
    ∃ r, RC r ∧
      45 * w + 45 * (2 * x) * J w n 2 + 30 * (2 * x)^2 * J w n 3 + 15 * (2 * x)^3 * J w n 4 +
       6 * (2 * x)^4 * J w n 5 = 45 * ap6 x + 64 * r := by
  refine ⟨96 * b^2 * w^3 * x^4 + 1260 * b * w^4 * x^4 - 216 * b * w^3 * x^4 + 150 * b * w^3 * x^3 +
      15 * b * w^2 * x^2 + 2 * w^5 * x^6 + 1417 * w^5 * x^4 + 2 * w^4 * x^7 + 2 * w^4 * x^6 -
      w^4 * x^5 - 945 * w^4 * x^4 + 197 * w^4 * x^3 + 2 * w^3 * x^7 + 2 * w^3 * x^6 +
      2 * w^3 * x^5 + 68 * w^3 * x^4 - 85 * w^3 * x^3 + 28 * w^3 * x^2 + 4 * w^2 * x^7 +
      2 * w^2 * x^6 + w^2 * x^5 + 2 * w^2 * x^4 + w^2 * x^3 - 6 * w^2 * x^2 + 4 * w^2 * x +
      4 * w * x^7 + 3 * w * x^6 + w * x^5 + w * x^4 + w * x^3 - w * x^2 + w + x^5 - 33 * x^4 -
      146 * x^3 - 25 * x^2 - 4 * x - 1, ?_, ?_⟩
  · regular_poly
  simp only [J, hn, ap6]
  push_cast
  linear_combination (32 * w^4 * x^4 + 32 * w^3 * x^5 + 32 * w^3 * x^4 - 8 * w^3 * x^3 +
      32 * w^2 * x^5 + 32 * w^2 * x^4 + 32 * w^2 * x^3 + 8 * w^2 * x^2 + 64 * w * x^5 +
      32 * w * x^4 + 24 * w * x^3 + 32 * w * x^2 + 14 * w * x + 64 * x^5 + 48 * x^4 + 16 * x^3 +
      20 * x^2 + 14 * x - 19) * ww

set_option maxHeartbeats 900000 in
theorem short_body (rx : RC x) (rw' : RC w) (rb : RC b)
    (ww : (1 - (2 * x)^2) * w = 1) (hn : (n : Cen K)^2 = 1 + 8 * b) :
    ∃ r, RC r ∧
      (n : Cen K)^2 * (3 * w + 2 * (2 * x) * J w n 2 + (2 * x)^2 * J w n 3) =
        3 * short6 x + 8 * r := by
  refine ⟨32 * b^2 * w^2 * x^2 + 60 * b * w^3 * x^2 - 8 * b * w^2 * x^2 + 12 * b * w^2 * x +
      3 * b * w + 2 * w^3 * x^4 + 7 * w^3 * x^2 + 2 * w^2 * x^3 - w^2 * x^2 + w^2 * x +
      2 * w * x^4 + 2 * w * x^3 + w * x^2 - x^2 - x, ?_, ?_⟩
  · regular_poly
  simp only [J, hn, short6]
  push_cast
  linear_combination (4 * w^2 * x^2 + 4 * w * x + 4 * x^2 + 4 * x + 3) * ww

/- Clearing odd denominators in both transfer identities. -/

theorem strip45 {k : ℕ} {r : Cen K} (h : RC r) (e : 45 * x = 45 * w + (k : Cen K) * r) :
    ∃ u : Cen K, RC u ∧ x = w + (k : Cen K) * u := by
  have s : Regular 2 ((45 : ℝ)⁻¹) := by
    simpa using (Regular.one 2).div_odd (r := 45) (by decide)
  have p : 45 * cs (K := K) ((45 : ℝ)⁻¹) = 1 := by
    rw [cs, ← map_ofNat (algebraMap ℝ (Cen K)) 45, ← map_mul]; norm_num
  refine ⟨_, (RC.real s).mul h, ?_⟩
  change x = w + (k : Cen K) * (cs ((45 : ℝ)⁻¹) * r)
  linear_combination cs ((45 : ℝ)⁻¹) * e - (x - w) * p

theorem big_coefs (K : Op m) :
    45 * cs (K := K) (γ 2) = 30 ∧ 45 * cs (K := K) (γ 3) = 15 ∧
    45 * cs (K := K) (γ 4) = 6 ∧ 45 * cs (K := K) (γ 5) = 2 := by
  have e (i : ℕ) : 45 * cs (K := K) (γ i) = cs (45 * γ i) := by rw [cs, cs, map_mul, map_ofNat]
  rw [e, e, e, e]
  rw [show 45 * γ 2 = 30 by norm_num [γ, Nat.factorial], show 45 * γ 3 = 15 by norm_num [γ, Nat.factorial],
    show 45 * γ 4 = 6 by norm_num [γ, Nat.factorial], show 45 * γ 5 = 2 by norm_num [γ, Nat.factorial]]
  simp only [cs, map_ofNat, true_and]

set_option maxHeartbeats 1000000 in
theorem large_model (h : Series2 f w) (ww : W f.t * w = 1) (rx : RC x) (e : f.t = 2 * x)
    (ho : n % 2 = 1) (hn : 6 < n) :
    ∃ d, RC d ∧ total f.t w n 0 = ap6 x + 64 * d := by
  obtain ⟨b, rb, v⟩ := square_odd K ho
  rw [W, e] at ww
  obtain ⟨r, u, j⟩ := six_body rx h.reg rb ww v
  obtain ⟨a, q, l⟩ := tail h 0 6 hn
  obtain ⟨g₂, g₃, g₄, g₅⟩ := big_coefs K
  have k := u.add (((rx.pow 5).mul (h.Jreg n 6).reg).add
    (((RC.lit 45).mul (rx.pow 6)).mul q.reg))
  apply strip45 (k := 64) k
  rw [l]
  simp only [sum_range_succ, sum_range_zero, zero_add, Nat.add_zero,
    (coeff01 K).1, (coeff01 K).2, pow_zero, pow_one, e, mul_one, one_mul]
  rw [show J w n 1 = w by rfl]
  linear_combination j + (2 * x)^2 * J w n 3 * g₂ + (2 * x)^3 * J w n 4 * g₃ +
    (2 * x)^4 * J w n 5 * g₄ + (2 * x)^5 * J w n 6 * g₅

theorem little_model (h : Series2 f w) (ww : W f.t * w = 1) (rx : RC x) (e : f.t = 2 * x)
    (ho : n % 2 = 1) (hn : 6 < n) :
    ∃ d, RC d ∧ (n : Cen K)^2 * total f.t w n 1 = short6 x + 8 * d := by
  obtain ⟨b, rb, v⟩ := square_odd K ho
  rw [W, e] at ww
  obtain ⟨r, u, j⟩ := short_body rx h.reg rb ww v
  obtain ⟨a, q, l⟩ := tail h 1 3 (by omega : 3 < n)
  obtain ⟨g₂, g₃, _⟩ := gammas K
  have k := u.add (((((RC.lit 3).mul ((RC.nat n).pow 2)).mul (rx.pow 3)).mul q.reg))
  apply triple (k := 8) k
  rw [l]
  simp only [sum_range_succ, sum_range_zero, zero_add, (coeff01 K).2, pow_zero, pow_one, e, mul_one, one_mul]
  rw [show J w n 1 = w by rfl]
  linear_combination j + (n : Cen K)^2 * ((2 * x) * J w n 2 * g₂ + (2 * x)^2 * J w n 3 * g₃)

end Fault.Arithmetic.Slice

/- Both five-bit factors have simple six-bit lifts. -/
namespace Fault.Arithmetic.Slice
open Q2 Finset

variable {m : ℕ} {K : Op m} {x a b l : Cen K}

theorem invert_six (rx : RC x) (ha : RC a) (hl : RC l) (p : (ap6 x + 64 * a) * l = 1) :
    ∃ r, RC r ∧ l = inv5 x + 64 * r := by
  have q : RC (inv5 x) := (RC.one.sub ((RC.lit 6).mul rx)).add ((RC.lit 8).mul (rx.pow 3))
  have t : RC (6 * x^7 + 26 * x^6 - 18 * x^4) :=
    ((((RC.lit 6).mul (rx.pow 7)).add ((RC.lit 26).mul (rx.pow 6))).sub ((RC.lit 18).mul (rx.pow 4)))
  refine ⟨_, (hl.mul (t.add (ha.mul q))).neg, ?_⟩
  unfold inv5
  unfold ap6 at p
  linear_combination (1 - 6 * x + 8 * x^3) * p

def extra6 (x : Cen K) := extra5 x + 32 * x^4

theorem extra_six (rx : RC x) (ha : RC a) (hb : RC b)
    (p : l = inv5 x + 64 * a) :
    ∃ r, RC r ∧ l + 2 * (2 * x)^2 * (l * (short6 x + 8 * b)) = extra6 x + 64 * r := by
  refine ⟨64 * a * b * x^2 + 32 * a * x^4 + 32 * a * x^3 + 8 * a * x^2 + a + 8 * b * x^5 -
      6 * b * x^3 + b * x^2 + 4 * x^7 + 4 * x^6 - 2 * x^5 - 3 * x^4, ?_, ?_⟩
  · regular_poly
  rw [p]
  unfold inv5 extra6 extra5 short6
  ring

theorem Filter.six (p : Filter m) (h : (m + 2) % 2 = 1) (u : 6 < m + 2) :
    ∃ x r s : Mat m, RC x ∧ key m * x = 1 ∧ RC r ∧ RC s ∧
      p.l = inv5 x + 64 * r ∧ p.mass = extra6 x + 64 * s := by
  obtain ⟨x, rx, e⟩ := p.f.twice
  have k := p.unit
  rw [e, mul_left_comm] at k
  have y : key m * x = 1 := twice_cancel (by rw [k, mul_one])
  obtain ⟨d, rd, q⟩ := large_model p.series p.eq rx e h u
  obtain ⟨z, rz, t⟩ := little_model p.series p.eq rx e h u
  obtain ⟨a, b⟩ := p.exact_factors h
  rw [q] at a
  rw [t] at b
  obtain ⟨r, v, f⟩ := invert_six rx rd p.l_series.reg a
  obtain ⟨s, w, g⟩ := extra_six rx v rz f
  exact ⟨x, r, s, rx, y, v, w, f, by rw [Filter.mass, e, b, g]⟩

end Fault.Arithmetic.Slice

/- The sum of the two distant endpoint values needs only two inverse moments. -/
namespace Fault.Arithmetic.Slice
open Q2 Finset

open Grid
variable {m : ℕ} {g : Field m (m + 1)} {x k r : Mat m}

theorem undo6 {j : Vec (m + 1)} {w : Mat m} (a : IU k) (b : RC r)
    (q : act k j = act (k * w + 64 * r) (tip m)) :
    ∃ y, RV y ∧ j = act w (tip m) + (64 : ℝ) • y := by
  obtain ⟨z, u, f⟩ := a
  refine ⟨_, (u.mul b).ap (pulse_reg _ 0), ?_⟩
  have p : z * (k * w + 64 * r) = w + 64 * (z * r) := by linear_combination w * f
  rw [← act_one (K := spine m) (v := j), ← f, act_mul, act_comm, q, ← act_mul, p, act_add, act_mul]
  exact congrArg (act w (tip m) + ·) (scaleNat 64 _)

def both (k x : Mat m) := -2 * k + 8 + 8 * x + 16 * x^2

theorem both_mul (e : k * x = 1) : (2 - k) * both k x = k^2 * (extra6 x + inv5 x) := by
  unfold both extra6 extra5 inv5
  linear_combination (12 * k - 8 - 16 * x - 8 * (k * x + 1) - 32 * x^2 * (k * x + 1)) * e

theorem end_sum (hg : Green g) (ho : (m + 2) % 2 = 1) (hn : 6 < m + 2) :
    Modulo 2 3 (size m * (g 0 (Fin.last (m + 1)) + g (Fin.last m) 0)) (wave (m + 1)) := by
  obtain ⟨p⟩ := filter_exists ho (by omega)
  obtain ⟨x, r, s, rx, e, rr, rs, a, b⟩ := p.six ho hn
  let v := (8 * size m) • topRow g + (8 * size m) • back (m + 1) (endRow g)
  obtain ⟨y, hy, eq⟩ := undo6 (w := both (key m) x - 4 * ((m + 2 : ℕ) : Mat m))
    (j := v) (screen_unit rx e) (((key_reg m).pow 2).mul (rs.add rr)) (by
      unfold v
      rw [act_add_v, paid_up hg p, paid_end hg p, a, b, ← act_add]
      apply congrArg (fun w : Mat m => act w (tip m))
      linear_combination -(both_mul e))
  have t : act (16 : Mat m) (stencil m (second (m + 2))) = (16 : ℝ) • stencil m (second (m + 2)) :=
    scaleNat 16 _
  have q : act (-2 * key m) (tip m) = -(2 : ℝ) • act (key m) (tip m) := by
    rw [neg_mul, act_neg, act_mul, act_two, neg_smul]
  rw [both, act_sub, act_mul (A := 4), act_four, scaleNat, act_add, act_mul (A := 16), invert_second ho e,
    t, act_add, act_mul (A := 8), invert_one ho e, eight_at, act_add, q, eight_at] at eq
  obtain ⟨z, w⟩ := tip_loss (i := Fin.last m) (by simp; omega)
  have i := congrFun eq (Fin.last m)
  have c : second (m + 2) (m + 1) = 0 := by unfold second; split_ifs <;> omega
  simp only [v, Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, neg_smul,
    z, w, stencil, Fin.val_last, c, Int.cast_zero, topRow] at i
  rw [show back (m + 1) (endRow g) (Fin.last m) = g 0 (Fin.last (m + 1)) by
    change g (Fin.last m).rev _ = _; rw [Fin.rev_last]] at i
  refine ⟨_, hy (Fin.last m), ?_⟩
  norm_num [size] at i ⊢
  linarith only [i]

end Fault.Arithmetic.Slice

/- Away from the first three cuts both end differences are periodic. -/
namespace Fault.Arithmetic.Slice
open Q2 Finset

open Grid
variable {m : ℕ} {g : Field m (m + 1)} {x : Mat m} {i : Row m}

theorem square_loss (hi : 3 ≤ i.val) : act ((key m)^2) (tip m) i = 0 := by
  have h := (tip_loss (i := i) (by omega)).2
  have a := (tip_loss (i := prev i) (by rw [Rim.left_val]; omega)).2
  have b := (tip_loss (i := next i) (by rw [Rim.right_val]; split <;> omega)).2
  rw [sq, act_mul]
  change 2 * act (key m) (tip m) i - line true (act (key m) (tip m)) i = 0
  simp [line, a, b, h]

theorem disp (k x : Mat m) (e : k * x = 1) :
    k^2 * inv5 x = k^2 - 6 * k + 8 * x ∧
    k^2 * extra6 x = k^2 - 6 * k + 8 - 8 * x + 32 * x^2 := by
  unfold extra6 extra5 inv5
  constructor
  · linear_combination (8 * x * (k * x + 1) - 6 * k) * e
  linear_combination ((32 * x^2 - 8 * x + 8) * (k * x + 1) - 6 * k) * e

theorem beam6 (hg : Green g) (ho : (m + 2) % 2 = 1) (hn : 6 < m + 2) (hi : 3 ≤ i.val) :
    Modulo 2 3 (size m * diff (g 0) i) (wave (i.val + 1) - 4 * second (m + 2) (i.val + 1)) ∧
    Modulo 2 3 (size m * diff (g (Fin.last m)) i.rev) (wave (i.val + 1)) := by
  obtain ⟨p⟩ := filter_exists ho (by omega)
  obtain ⟨x, r, s, rx, e, rr, rs, a, b⟩ := p.six ho hn
  have u := paid_up hg p
  have d := paid_end hg p
  rw [act_scale_v, bank_up hg, b, mul_add ((key m)^2), (disp _ _ e).2] at u
  have c : act (2 - key m) (back (m + 1) (endRow g)) = back (m + 1) (deriv m (g (Fin.last m))) := by
    rw [← bank_end hg, ← neg_neg (back _ _), ← reflected, act_neg_v, act_comm, reflected, neg_neg]
  rw [act_scale_v, c, a, mul_add ((key m)^2), (disp _ _ e).1] at d
  have clean (v : Mat m) : act ((key m)^2 * (64 * v)) (tip m) =
      (64 : ℝ) • act ((key m)^2 * v) (tip m) := by
    rw [mul_left_comm, act_mul (A := 64)]
    exact scaleNat 64 _
  have e₀ : act (6 : Mat m) (act (key m) (tip m)) = (6 : ℝ) • act (key m) (tip m) := scaleNat 6 _
  have e₁ : act (32 : Mat m) (stencil m (second (m + 2))) = (32 : ℝ) • stencil m (second (m + 2)) :=
    scaleNat 32 _
  rw [act_add, act_add, clean, act_add, act_mul (A := 32), invert_second ho e, e₁, act_sub, act_mul (A := 8),
    invert_one ho e, eight_at, act_add, eight_at, act_sub, act_mul (A := 6), e₀, act_mul (A := -4 * _),
    act_mul (A := -4), act_neg, act_four, scaleNat, act_sub, act_two] at u
  rw [act_add, clean, act_add, act_mul (A := 8), invert_one ho e, eight_at, act_sub, act_mul (A := 6), e₀] at d
  obtain ⟨z, w⟩ := tip_loss (i := i) (by omega)
  have y := square_loss hi
  have j := congrFun u i
  have k := congrFun d i
  simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, z, w, y,
    stencil] at j k
  rw [show deriv m (g 0) i = diff (g 0) i by rfl] at j
  rw [show back (m + 1) (deriv m (g (Fin.last m))) i = diff (g (Fin.last m)) i.rev by rfl] at k
  constructor
  · refine ⟨_, ((((key_reg m).pow 2).mul rs).ap (pulse_reg _ 0) i).neg, ?_⟩
    norm_num [size] at j ⊢
    linarith only [j]
  refine ⟨_, (((key_reg m).pow 2).mul rr).ap (pulse_reg _ 0) i, ?_⟩
  norm_num [size] at k ⊢
  linarith only [k]

end Fault.Arithmetic.Slice

/- Antidifferences along the first and last cuts. -/
namespace Fault.Arithmetic.Slice
open Q2 hiding B C

open Grid Region
variable {m : ℕ} {g : Field m (m + 1)} {i : Row m} {j : Axis m}

def wobble (j : ℕ) : ℤ := if j % 4 ≥ 2 then 1 else 0
def bend (n j : ℕ) : ℤ := wobble j + 4 * ((((j + 1 + (if n % 4 ≥ 2 then 2 else 0)) / 4) % 2 : ℕ) : ℤ)
def fst8 (n j : ℕ) : ℤ := wave (n - 1) + bend n (n - 1) - bend n j
def lst8 (n j : ℕ) : ℤ := wobble j - wobble (n - 1)

theorem wobble_step (n j : ℕ) : lst8 n (j + 1) - wave (j + 1) = lst8 n j := by
  unfold lst8 wobble wave
  split_ifs <;> omega

theorem bend_step (n j : ℕ) :
    (8 : ℤ) ∣ fst8 n (j + 1) + (wave (j + 1) - 4 * second n (j + 1)) - fst8 n j := by
  unfold fst8
  rw [show ∀ a b c d : ℤ, a - b + c - (a - d) = d - b + c by intros; ring]
  unfold bend wobble wave second
  split_ifs <;> omega

theorem limits (hg : Green g) (ho : (m + 2) % 2 = 1) (hn : 6 < m + 2) (hj : 3 ≤ j.val) :
    Modulo 2 3 (size m * (g 0 j + g (Fin.last m) 0)) (fst8 (m + 2) j.val) ∧
    Modulo 2 3 (size m * (g (Fin.last m) j.rev - g (Fin.last m) 0)) (lst8 (m + 2) j.val) := by
  induction k : j.rev.val using Nat.strong_induction_on generalizing j with
  | h a ih =>
    induction j using Fin.lastCases with
    | last =>
      rw [Fin.rev_last, Fin.val_last, sub_self, mul_zero]
      simp only [fst8, lst8, show m + 2 - 1 = m + 1 by omega, add_sub_cancel_right, sub_self]
      exact ⟨end_sum hg ho hn, Modulo.zero _ _⟩
    | cast i =>
      have p : 3 ≤ i.val := hj
      obtain ⟨x, y⟩ := ih i.succ.rev.val (by
        rw [Fin.val_rev] at k ⊢
        change m + 2 - (i.val + 1) = a at k
        rw [Fin.val_succ]; omega) (j := i.succ) (by rw [Fin.val_succ]; omega) rfl
      obtain ⟨l, r⟩ := beam6 hg ho hn p
      rw [Fin.val_succ] at x y
      constructor
      · convert (x.add l).changeInt (show (2 : ℤ)^3 ∣ fst8 (m + 2) (i.val + 1) +
          (wave (i.val + 1) - 4 * second (m + 2) (i.val + 1)) - fst8 (m + 2) i.val from bend_step _ _) using 1
        unfold diff
        ring
      change Modulo 2 3 _ (lst8 (m + 2) i.val)
      rw [← wobble_step (m + 2) i.val]
      convert y.sub r using 1
      rw [diff, Fin.rev_castSucc, Fin.rev_succ]
      ring

end Fault.Arithmetic.Slice
