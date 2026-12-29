import GridFault.Odd.Enclosure

/-!
# Uniform bounds in the central and outer windows
-/

noncomputable section

/- Locate the two comparison cuts on either side of one third of the width. -/
namespace Fault.Square.Beam
open Grid Finset Real

variable {m n k : ℕ}

open Enclose

def splitAt (m : ℕ) := (m + 2 + 2) / 3
def firstCut (m : ℕ) := ix m (splitAt m - 2)
def innerRow (m : ℕ) := Rim.cap m (splitAt m)
def leftRow (m : ℕ) := Rim.cap m (49 * (m + 2) / 125)
def outerRow (m : ℕ) := Rim.cap m (7 * (m + 2) / 20)

theorem point_left (h : 150 ≤ m + 2) :
    Covers axisBox (2 * cos (phi (0 : Row m))) := by
  have a : phi (0 : Row m) = angle (m + 2) := by simp [phi]
  rw [a]
  apply cover_band (by decide)
  · have t := (angle_pos (by omega : 0 < m + 2)).le
    have u := pow_le_pow_left₀ t (angle_bound _ h) 2
    norm_num
    linarith only [cosine_bound t, u]
  norm_num
  linarith only [cos_le_one (angle (m + 2))]

theorem cos_move {x y : ℝ} (e : x ≤ y) : cos x - cos y ≤ y - x := by
  have a := abs_sin_le_abs (x := (y - x) / 2)
  rw [abs_of_nonneg (by linarith : 0 ≤ (y - x) / 2)] at a
  have h := (abs_mul (sin ((x + y) / 2)) (sin ((y - x) / 2))).le.trans
    (mul_le_of_le_one_left (abs_nonneg _) (abs_sin_le_one _))
  have q := (le_abs_self _).trans (h.trans a)
  have p : cos x - cos y = 2 * (sin ((x + y) / 2) * sin ((y - x) / 2)) := by
    have c := cos_sub ((x + y) / 2) ((y - x) / 2)
    have d := cos_add ((x + y) / 2) ((y - x) / 2)
    rw [show (x + y) / 2 - (y - x) / 2 = x by ring] at c
    rw [show (x + y) / 2 + (y - x) / 2 = y by ring] at d
    linarith only [c, d]
  linarith only [p, q]

theorem thirds (h : 150 ≤ m + 2) :
    1 ≤ 2 * cos (phi (firstCut m)) ∧ 2 * cos (phi (firstCut m)) ≤ 1.042 ∧
    0.972 ≤ 2 * cos (phi (next (firstCut m))) ∧ 2 * cos (phi (next (firstCut m))) ≤ 1 := by
  let a := phi (firstCut m)
  let b := phi (next (firstCut m))
  have p : 3 * pos (firstCut m) ≤ m + 2 ∧ m + 2 ≤ 3 * pos (next (firstCut m)) ∧
      3 * pos (next (firstCut m)) ≤ m + 2 + 2 := by
    unfold pos firstCut
    rw [ix_next (by unfold splitAt; omega), ix_val (by unfold splitAt; omega),
      ix_val (by unfold splitAt; omega)]
    unfold splitAt; omega
  have u : (3 : ℝ) * pos (firstCut m) ≤ ((m + 2 : ℕ) : ℝ) := by exact_mod_cast p.1
  have v : ((m + 2 : ℕ) : ℝ) ≤ 3 * pos (next (firstCut m)) := by exact_mod_cast p.2.1
  have w : (3 : ℝ) * pos (next (firstCut m)) ≤ ((m + 2 : ℕ) : ℝ) + 2 := by exact_mod_cast p.2.2
  have f : b = a + angle (m + 2) := by
    have nz : firstCut m ≠ Fin.last m := by
      rw [firstCut, Ne, Fin.ext_iff, ix_val (by unfold splitAt; omega), Fin.val_last]
      unfold splitAt; omega
    unfold b a phi phase
    rw [pos_after nz, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
  have l := (angle_pos (by omega : 0 < m + 2)).le
  have t := full_phase (by omega : 0 < m + 2)
  have low : a ≤ π / 3 := by
    unfold a phi phase
    linarith only [mul_le_mul_of_nonneg_right u l, t]
  have high : π / 3 ≤ b := by
    unfold b phi phase
    linarith only [mul_le_mul_of_nonneg_right v l, t]
  have gap : b - π / 3 ≤ 2 / 3 * angle (m + 2) := by
    unfold b phi phase
    linarith only [mul_le_mul_of_nonneg_right w l, t]
  have a₀ : 0 < a := phase_pos (pos_pos _) (pos_le _)
  have bπ : b < π := phase_lt (pos_le _)
  have x := cos_le_cos_of_nonneg_of_le_pi a₀.le (by linarith only [pi_pos]) low
  have y := cos_le_cos_of_nonneg_of_le_pi (by linarith only [pi_pos]) bπ.le high
  have z := angle_bound _ h
  change 1 ≤ 2 * cos a ∧ 2 * cos a ≤ 1.042 ∧ 0.972 ≤ 2 * cos b ∧ 2 * cos b ≤ 1
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith only [x, y, cos_pi_div_three, cos_move low, cos_move high,
    f, gap, z, high, low]

/- Rounding a row index incurs at most half a mesh width. The stated windows include every residue
class of the order. -/

theorem row_bound {j : Axis m} {p q : ℕ} (a : p * (m + 2) ≤ (2 * j.val + 1) * 50000)
    (b : (2 * j.val + 1) * 50000 ≤ q * (m + 2)) :
    (p : ℝ) / 100000 ≤ theta j ∧ theta j ≤ (q : ℝ) / 100000 := by
  have n : 0 < ((m + 2 : ℕ) : ℝ) := by positivity
  have l : (p : ℝ) * ((m + 2 : ℕ) : ℝ) ≤ (2 * j.val + 1) * 50000 := by exact_mod_cast a
  have u : (2 * (j.val : ℝ) + 1) * 50000 ≤ q * ((m + 2 : ℕ) : ℝ) := by exact_mod_cast b
  rw [theta, point, le_div_iff₀ n, div_le_iff₀ n]
  constructor <;> linarith only [l, u]

theorem inner_window (h : 150 ≤ m + 2) :
    1 / 3 ≤ theta (innerRow m) ∧ theta (innerRow m) ≤ 34120 / 100000 := by
  have t : (innerRow m).val = (m + 2 + 2) / 3 := ix_val (by unfold splitAt; omega)
  have a : m + 2 ≤ 3 * (innerRow m).val := by omega
  have p : ((m + 2 : ℕ) : ℝ) ≤ 3 * (innerRow m).val := by exact_mod_cast a
  have b := row_bound (j := innerRow m) (p := 33330) (q := 34120) (by omega) (by omega)
  constructor
  · rw [theta, point, le_div_iff₀ (by positivity)]
    linarith only [p]
  simpa using b.2

theorem left_window (h : 150 ≤ m + 2) :
    38860 / 100000 ≤ theta (leftRow m) ∧ theta (leftRow m) ≤ 39540 / 100000 := by
  have t : (leftRow m).val = 49 * (m + 2) / 125 := ix_val (by omega)
  simpa using row_bound (j := leftRow m) (p := 38860) (q := 39540) (by omega) (by omega)

theorem outer_window (h : 150 ≤ m + 2) :
    34660 / 100000 ≤ theta (outerRow m) ∧ theta (outerRow m) ≤ 35340 / 100000 := by
  have t : (outerRow m).val = 7 * (m + 2) / 20 := ix_val (by omega)
  simpa using row_bound (j := outerRow m) (p := 34660) (q := 35340) (by omega) (by omega)

theorem row_order (h : 150 ≤ m + 2) :
    leftRow m < (leftRow m).rev ∧ innerRow m < (innerRow m).rev ∧
    outerRow m < (outerRow m).rev ∧ (firstCut m).val + 2 ≤ (innerRow m).val ∧
    3 ≤ (innerRow m).val := by
  simp only [Fin.lt_def, Fin.val_rev, leftRow, outerRow, innerRow, Rim.cap, firstCut, splitAt,
    ix_val (show 49 * (m + 2) / 125 ≤ m + 1 by omega), ix_val (show 7 * (m + 2) / 20 ≤ m + 1 by omega),
    ix_val (show (m + 2 + 2) / 3 ≤ m + 1 by omega), ix_val (show (m + 2 + 2) / 3 - 2 ≤ m by omega)]
  omega

end Fault.Square.Beam

/- The finite interval checks reduce to integer operations in the kernel. -/
namespace Fault.Enclose
set_option maxRecDepth 100000
set_option maxHeartbeats 12000000

theorem inside : Inner innerBox (scale 33330 34120) := by decide +kernel

theorem cut1 : Left axisBox (scale 38860 39090) := by decide +kernel

theorem cut2 : Left axisBox (scale 39090 39310) := by decide +kernel

theorem cut3 : Left axisBox (scale 39310 39540) := by decide +kernel

end Fault.Enclose

/- The left boundary and the inner reference point lie in checked boxes. -/
namespace Fault.Square.Beam
open Grid Finset Real

variable {m n k : ℕ}

open Enclose

theorem cover_left (h : 150 ≤ m + 2) :
    ∃ y, Covers y (theta (leftRow m)) ∧ Left axisBox y := by
  have e := left_window h
  rcases le_total (theta (leftRow m)) (39090 / 100000) with a|a
  · refine ⟨_, ?_, cut1⟩
    apply cover_band (by decide) <;> norm_num <;> linarith
  rcases le_total (theta (leftRow m)) (39310 / 100000) with b|b
  · refine ⟨_, ?_, cut2⟩
    apply cover_band (by decide) <;> norm_num <;> linarith
  refine ⟨_, ?_, cut3⟩
  apply cover_band (by decide) <;> norm_num <;> linarith

theorem left_checks (h : 150 ≤ m + 2) :
    let x := phi (0 : Row m)
    let t := theta (leftRow m)
    129 * total (m + 2) (V (m + 2) x t) < 1000 * total (m + 2) (K (m + 2) x t) ∧
      128 * total (m + 2) (H (m + 2) x t) + total (m + 2) (V (m + 2) x t) <
        1000 * total (m + 2) (K (m + 2) x t) := by
  obtain ⟨y, v, w⟩ := cover_left h
  have e := left_window h
  exact w.sound h (sine_phi _) (point_left h) v (by linarith) (by linarith)

theorem inner_check (h : 150 ≤ m + 2) :
    let x := phi (firstCut m)
    let t := theta (innerRow m)
    total (m + 2) (V (m + 2) x t) < total (m + 2) (H (m + 2) x t) := by
  have d := thirds h
  have e := inner_window h
  apply inside.sound h (sine_phi _)
  · apply cover_band (by decide) <;> norm_num <;> linarith
  · apply cover_band (by decide) <;> norm_num <;> linarith
  · exact e.1
  linarith

end Fault.Square.Beam

namespace Fault.Enclose
set_option maxRecDepth 100000
set_option maxHeartbeats 12000000

theorem outA1 : Outer (scale 97200 98600) (scale 34660 34830) := by decide +kernel

theorem outA2 : Outer (scale 97200 98600) (scale 34830 35000) := by decide +kernel

theorem outA3 : Outer (scale 97200 98600) (scale 35000 35170) := by decide +kernel

theorem outA4 : Outer (scale 97200 98600) (scale 35170 35340) := by decide +kernel

theorem outB1 : Outer (scale 98600 100000) (scale 34660 34830) := by decide +kernel

theorem outB2 : Outer (scale 98600 100000) (scale 34830 35000) := by decide +kernel

theorem outB3 : Outer (scale 98600 100000) (scale 35000 35170) := by decide +kernel

theorem outB4 : Outer (scale 98600 100000) (scale 35170 35340) := by decide +kernel

end Fault.Enclose

/- The outer point uses two angular intervals and four intervals across the row. -/
namespace Fault.Square.Beam
open Grid Finset Real

variable {m n k : ℕ}

open Enclose

theorem split_cover (h : 150 ≤ m + 2) (c : Span)
    (p : Outer c (scale 34660 34830)) (q : Outer c (scale 34830 35000))
    (r : Outer c (scale 35000 35170)) (s : Outer c (scale 35170 35340)) :
    ∃ y, Covers y (theta (outerRow m)) ∧ Outer c y := by
  have e := outer_window h
  rcases le_total (theta (outerRow m)) (34830 / 100000) with a|a
  · refine ⟨_, ?_, p⟩
    apply cover_band (by decide) <;> norm_num <;> linarith
  rcases le_total (theta (outerRow m)) (35000 / 100000) with b|b
  · refine ⟨_, ?_, q⟩
    apply cover_band (by decide) <;> norm_num <;> linarith
  rcases le_total (theta (outerRow m)) (35170 / 100000) with z|z
  · refine ⟨_, ?_, r⟩
    apply cover_band (by decide) <;> norm_num <;> linarith
  refine ⟨_, ?_, s⟩
  apply cover_band (by decide) <;> norm_num <;> linarith

theorem cover_outer (h : 150 ≤ m + 2) :
    ∃ c y, Covers c (2 * cos (phi (next (firstCut m)))) ∧
      Covers y (theta (outerRow m)) ∧ Outer c y := by
  have d := thirds h
  rcases le_total (2 * cos (phi (next (firstCut m)))) 0.986 with a|a
  · obtain ⟨y, q, v⟩ := split_cover h _ outA1 outA2 outA3 outA4
    refine ⟨_, y, ?_, q, v⟩
    apply cover_band (by decide) <;> norm_num <;> linarith
  obtain ⟨y, q, v⟩ := split_cover h _ outB1 outB2 outB3 outB4
  refine ⟨_, y, ?_, q, v⟩
  apply cover_band (by decide) <;> norm_num <;> linarith

theorem outer_checks (h : 150 ≤ m + 2) :
    let x := phi (next (firstCut m))
    let t := theta (outerRow m)
    1000 * total (m + 2) (H (m + 2) x t) < 985 * total (m + 2) (V (m + 2) x t) ∧
      351 * total (m + 2) (V (m + 2) x t) < 1000 * total (m + 2) (K (m + 2) x t) := by
  obtain ⟨c, y, u, v, w⟩ := cover_outer h
  have e := outer_window h
  exact w.sound h (sine_phi _) u v (by linarith) (by linarith)

end Fault.Square.Beam

/- Translate the off-center tests into inequalities for the grid's normalized coordinates. -/
namespace Fault.Square.Beam
open Grid Finset Real

variable {m n k : ℕ}

open Rim
variable {g : Grid.Field m (m + 1)}

def slack (m : ℕ) := 21 / ((m + 2 : ℕ) : ℝ)^2

theorem slack_small (h : 150 ≤ m + 2) : slack m ≤ 1 / 1000 := by
  have t : (150 : ℝ) ≤ ((m + 2 : ℕ) : ℝ) := by exact_mod_cast h
  rw [slack, div_le_iff₀ (by positivity)]
  linarith only [pow_le_pow_left₀ (by norm_num) t 2]

theorem left_ratios (hg : Green g) (h : 150 ≤ m + 2) :
    slack m + small < coord g (Fin.last m) (leftRow m) ∧
    slack m + small * coord g 0 (leftRow m) < coord g (Fin.last m) (leftRow m) := by
  obtain ⟨a, b⟩ := left_checks h
  obtain ⟨u, v⟩ := coord_pair hg 0 (leftRow m)
  rw [Fin.rev_zero] at v
  rw [u, v]
  have e := v_pos hg 0 (leftRow m)
  have d := mul_le_mul_of_nonneg_right (slack_small h) e.le
  constructor
  · rw [lt_div_iff₀ e, small]
    linarith only [a, d]
  rw [lt_div_iff₀ e, add_mul, mul_assoc, div_mul_cancel₀ _ e.ne', small]
  linarith only [b, d]

theorem inner_ratio (hg : Green g) (h : 150 ≤ m + 2) : 1 < coord g (firstCut m) (innerRow m) := by
  rw [(coord_pair hg _ _).1, one_lt_div (v_pos hg ..)]
  exact inner_check h

theorem outer_ratios (hg : Green g) (h : 150 ≤ m + 2) :
    coord g (next (firstCut m)) (outerRow m) < threshold ∧
      slack m + large < coord g (next (firstCut m)).rev (outerRow m) := by
  obtain ⟨a, b⟩ := outer_checks h
  obtain ⟨u, v⟩ := coord_pair hg (next (firstCut m)) (outerRow m)
  have e := v_pos hg (next (firstCut m)) (outerRow m)
  rw [u, v, div_lt_iff₀ e, lt_div_iff₀ e, threshold, large]
  exact ⟨by linarith only [a], by linarith only [b, mul_le_mul_of_nonneg_right (slack_small h) e.le]⟩

end Fault.Square.Beam

/- The scaled last-row test uses monotonicity of the bottom current up to the middle. -/
namespace Fault.Square.Beam
open Grid Finset Real

variable {m n k : ℕ}

open Rim Enclose

variable {g : Grid.Field m (m + 1)} {b : ℕ}

theorem middle_bounds (hg : Green g) (p : Half m b) (h : 150 ≤ m + 2) :
    let r := cap m b
    let t := cap m (b + 1)
    let n := ((m + 2 : ℕ) : ℝ)
    n^2 * strike g 0 t < 21 * bottom g 0 t ∧
      128 * (n * side g 0 r) + 140 * bottom g 0 t < 1000 * (n * side g (Fin.last m) r) := by
  obtain ⟨l, u⟩ := mid.sound h (sine_phi _) (point_left h)
  obtain ⟨a, c⟩ := last_theta p.order
  have v := sumV hg 0 (cap m (b + 1))
  rw [a] at v
  have t := sumP hg 0 (cap m (b + 1))
  rw [a, p.axis] at t
  have x := sumH hg 0 (cap m b)
  have y := sumK hg 0 (cap m b)
  rw [c] at x
  rw [c, Fin.rev_zero] at y
  obtain ⟨q, w⟩ := to_last (m + 2) (phi (0 : Row m))
  rw [t, v] at l
  rw [q, w, v, x, y] at u
  dsimp only
  constructor <;> apply lt_of_mul_lt_mul_left _ (factor_pos (0 : Row m)).le
  · linarith only [l]
  linarith only [u]

theorem axis_ratios (hg : Green g) (p : Half m b) (h : 150 ≤ m + 2) :
    displacement g (cap m (b + 1)) 0 < slack m ∧
    slack m + small * coord g 0 (cap m b) < coord g (Fin.last m) (cap m b) := by
  obtain ⟨l, u⟩ := middle_bounds hg p h
  have n : (150 : ℝ) ≤ ((m + 2 : ℕ) : ℝ) := by exact_mod_cast h
  have nn : 0 < ((m + 2 : ℕ) : ℝ) := by positivity
  have c := hg.bottom_pos 0 (cap m b)
  have e := p.order
  have r : cap m b < cap m (b + 1) := ix_lt (by omega) (by omega)
  have lt : bottom g 0 (cap m b) < bottom g 0 (cap m (b + 1)) :=
    add_lt_add (hg.decreases 0 (Fin.rev_lt_rev.mpr r))
      (hg.decreases (Fin.rev 0) (Fin.rev_lt_rev.mpr r))
  constructor
  · rw [displacement, slack, div_lt_div_iff₀ (hg.top_pos ..) (sq_pos_of_pos nn)]
    rw [bottom, cap, p.axis] at l
    rw [cap]; linarith only [l]
  have bound : slack m * ((m + 2 : ℕ) : ℝ) ≤ 140 / 1000 := by
    rw [slack, sq, ← div_div, div_mul_cancel₀ _ nn.ne', div_le_iff₀ nn]
    linarith only [n]
  have d := bottom_rev g (0 : Row m) (cap m b)
  rw [Fin.rev_zero] at d
  rw [coord, coord, d, lt_div_iff₀ c, add_mul, mul_assoc, div_mul_cancel₀ _ c.ne', small]
  apply lt_of_mul_lt_mul_left _ nn.le
  linarith only [lt, u, mul_le_mul_of_nonneg_right bound c.le]

end Fault.Square.Beam

/- A telescoping identity fixes the common physical scale of the sine modes. -/
namespace Fault.Square.Beam
open Grid Finset Real

variable {m n k : ℕ}

theorem one_sine (a t : ℝ) :
    4 * sin a * (sin t * sin t) = 2 * sin a + sin (2 * t - a) - sin (2 * t + a) := by
  rw [sin_sub, sin_add, cos_two_mul']
  linear_combination (2 * sin a) * sin_sq_add_cos_sq t

theorem sine_sum (a : ℝ) (l : ℕ) :
    4 * sin a * series (fun k => sin (k * a) * sin (k * a)) 1 l =
      2 * l * sin a + sin a - sin ((2 * l + 1) * a) := by
  induction l with
  | zero => simp [series]
  | succ l ih =>
    rw [series, sum_range_succ, mul_add, one_sine]
    unfold series at ih
    rw [ih]
    push_cast
    ring_nf

theorem norm_sine (m : ℕ) : weight (hmode m) = ((m + 2 : ℕ) : ℝ) / 2 := by
  let n := m + 2
  let x := angle n
  have p : 0 < sin x := by simpa [x, n] using sine_pos (n := m + 2) (k := 1) (by omega) (by omega)
  have a := sine_sum x (m + 1)
  have h : ((m + 2 : ℕ) : ℝ) * x = π := full_phase (by omega)
  have j : (2 * ((m + 1 : ℕ) : ℝ) + 1) * x = 2 * π - x := by push_cast at h ⊢; linarith only [h]
  rw [j, sin_two_pi_sub, series_fin] at a
  have t : weight (hmode m) =
      ∑ i : Row m, sin ((pos i : ℝ) * x) * sin ((pos i : ℝ) * x) := by
    simp only [weight, hmode_start, phase, x, n]
  rw [t]
  apply mul_left_cancel₀ (show 4 * sin x ≠ 0 by positivity)
  unfold pos at *
  push_cast at a ⊢
  linarith only [a]

/- Uniform upper bound at the midline, mode by mode. -/

def peak (n : ℕ) (x : ℝ) (k : ℕ) := sin x * V n x (1 / 2) k

theorem half_column (a : 1 ≤ k) (b : k < n) :
    column n k ((1 / 2) * n) =
      slope n k / (exp (n * beta n k) - (exp (n * beta n k))⁻¹) := by
  have t := (decay_beta n).pos a b
  have hn : 0 < n := by omega
  have d : 1 < exp (n * beta n k) := one_lt_exp_iff.mpr (by positivity)
  have r := exp_pos (n * beta n k)
  have f : tail n k (1 / 2) = (exp (n * beta n k))⁻¹ := by
    rw [tail, show 1 / 2 * height n k = n * beta n k by unfold height; ring, exp_neg]
  have g : tail n k 1 = (exp (n * beta n k))⁻¹^2 := by
    rw [← f, tail, tail, ← exp_nat_mul]
    push_cast; congr 1; ring
  rw [at_half a b, f, g]
  have l : exp (n * beta n k) - (exp (n * beta n k))⁻¹ ≠ 0 :=
    sub_ne_zero.mpr (ne_of_gt ((inv_lt_one_of_one_lt₀ d).trans d))
  have q := (decay_one a b).ne
  rw [g] at q
  rw [mul_div_assoc', div_eq_div_iff (sub_ne_zero.mpr q.symm) l]
  field_simp; ring

theorem peak_bound (h : 51 ≤ n) (a : 1 ≤ k) (b : k < n) {x : ℝ} (p : 0 < sin x) :
    (k : ℝ)^3 * peak n x k ≤ 2 * late k := by
  let d := exp (n * beta n k) - (exp (n * beta n k))⁻¹
  have y : base k ^ k ≤ 53 / 50 * d := den_last a (exp_decay h a b)
  have t : 0 < base k^k := pow_pos (base_pos _) _
  have z : 0 < d := pos_of_mul_pos_right (t.trans_le y) (by norm_num)
  have q : |(1 + sign k) * sin (k * x) * slope n k| ≤ 2 := by
    rw [abs_mul, abs_mul]
    have w : |1 + sign k| ≤ 2 := (abs_add_le ..).trans (by rw [abs_one, sign_abs]; norm_num)
    exact (mul_le_mul (mul_le_mul w (abs_sin_le_one _) (abs_nonneg _) (by norm_num))
      (slope_bound n k) (abs_nonneg _) (by norm_num)).trans (by norm_num)
  rw [peak, V, raw, half_column a b, ratio]
  change (k : ℝ)^3 * (sin x * ((1 + sign k) * (sin (k * x) / sin x * (slope n k / d)))) ≤ _
  rw [show sin x * ((1 + sign k) * (sin (k * x) / sin x * (slope n k / d))) =
      (1 + sign k) * sin (k * x) * slope n k / d by field_simp; ring]
  have w := div_le_div_of_nonneg_right (le_trans (le_abs_self _) q) z.le
  apply le_trans (mul_le_mul_of_nonneg_left w (by positivity))
  rw [late, mul_div_assoc', mul_div_assoc', div_le_div_iff₀ z t]
  linarith only [mul_le_mul_of_nonneg_left y (by positivity : (0 : ℝ) ≤ (k : ℝ)^3)]

/- Control the entire lower current by integrating the mode bound on the middle row. -/

theorem peak_sum (h : 51 ≤ n) {x : ℝ} (p : 0 < sin x) :
    sin x * total n (V n x (1 / 2)) < 2 / 3 := by
  let L := n - 3
  have r : n - 1 = L + 1 + 1 := by unfold L; omega
  have a : sin x * total n (V n x (1 / 2)) = series (peak n x) 1 (n - 1) := by
    simp only [total, series, mul_sum, peak]
  have b : peak n x 1 < 1 / 2 := by
    have z := peak_bound h le_rfl (by omega : 1 < n) p
    norm_num [late, base] at z
    linarith only [z]
  have c : peak n x 2 = 0 := by norm_num [peak, V, sign]
  have d : series (peak n x) 3 L ≤ 2 / 27 * series late 3 L := by
    rw [series, series, mul_sum]
    apply sum_le_sum
    intro i u
    have e : i < L := mem_range.mp u
    let j := 3 + i
    have l : 3 ≤ j := by unfold j; omega
    have t : j < n := by unfold L at e; unfold j; omega
    change peak n x j ≤ 2 / 27 * late j
    have z := peak_bound h (by omega) t p
    rcases le_total (peak n x j) 0 with w|w
    · exact w.trans (mul_nonneg (by norm_num) (late_pos (by omega)).le)
    have v : (27 : ℝ) ≤ (j : ℝ)^3 := by
      exact_mod_cast (show 27 ≤ j^3 from Nat.pow_le_pow_left l 3)
    linarith only [z, mul_le_mul_of_nonneg_right v w]
  have z := late_cost (n - 1) (by omega)
  rw [r, peel, peel] at z
  rw [a, r, peel, peel, c]
  linarith only [b, d, z, late_pos (k := 1) (by decide), late_pos (k := 2) (by decide)]

open Rim
variable {g : Grid.Field m (m + 1)} {b : ℕ}

theorem mid_cap (hg : Green g) (p : Half m b) (hn : 150 ≤ m + 2) (i : Row m) :
    ((m + 2 : ℕ) : ℝ) * bottom g i (cap m (b + 1)) < 4 / 3 := by
  have t := sumV hg i (cap m (b + 1))
  rw [(last_theta p.order).1] at t
  have q := peak_sum (show 51 ≤ m + 2 by omega) (sine_phi i)
  rw [t, factor, norm_sine, ← mul_assoc, mul_div_cancel₀ _ (sine_phi i).ne'] at q
  linarith only [q]

theorem upper_bottom (hg : Green g) (p : Half m b) (hn : 150 ≤ m + 2) (s : Site m) :
    ((m + 2 : ℕ) : ℝ) * bottom g s.i s.j < 4 / 3 := by
  have t := mid_cap hg p hn s.i
  have u : s.j < cap m (b + 1) := by
    have r := Fin.lt_def.mp s.upper
    rw [Fin.val_rev] at r
    have y := p.order
    rw [Fin.lt_def, ix_val (by omega)]; omega
  have v : bottom g s.i s.j < bottom g s.i (cap m (b + 1)) :=
    add_lt_add (hg.decreases s.i (Fin.rev_lt_rev.mpr u))
      (hg.decreases _ (Fin.rev_lt_rev.mpr u))
  exact (mul_lt_mul_of_pos_left v (by positivity : 0 < ((m + 2 : ℕ) : ℝ))).trans t

end Fault.Square.Beam
