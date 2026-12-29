import GridFault.Odd.Rim

/-!
# Geometric control of the mode expansion
-/

noncomputable section

/- Interpret the four normalized sums as currents at an arbitrary site. -/
namespace Fault.Square.Beam
open Grid Finset Real

variable {m n k : ℕ}

variable {g : Grid.Field m (m + 1)}

theorem sumH (hg : Green g) (i : Row m) (j : Axis m) :
    total (m + 2) (H (m + 2) (phi i) (theta j)) = factor i * side g i j := by
  have a := south hg i j
  have b := south hg i j.rev
  rw [theta_flip, Fin.rev_rev] at b
  simp only [total, series, H, sum_sub_distrib] at a b ⊢
  rw [a, b, side, mul_sub]

theorem sumK (hg : Green g) (i : Row m) (j : Axis m) :
    total (m + 2) (K (m + 2) (phi i) (theta j)) = factor i * side g i.rev j := by
  have a := south_flip hg i j
  have b := south_flip hg i j.rev
  rw [theta_flip, Fin.rev_rev] at b
  simp only [total, series, K, H, mul_sub, sum_sub_distrib] at a b ⊢
  rw [a, b, side, mul_sub]

theorem sumV (hg : Green g) (i : Row m) (j : Axis m) :
    total (m + 2) (V (m + 2) (phi i) (theta j)) = factor i * bottom g i j := by
  have a := south hg i j
  have b := south_flip hg i j
  simp only [total, series, V, add_mul, one_mul, sum_add_distrib] at a b ⊢
  rw [a, b, bottom, top, mul_add]

theorem sumP (hg : Green g) (i : Row m) (j : Axis m) :
    total (m + 2) (P (m + 2) (phi i) (theta j)) =
      ((m + 2 : ℕ) : ℝ)^2 * factor i * strike g i j.rev := by
  have f (k : Row m) : P (m + 2) (phi i) (theta j) (pos k) =
      (((m + 2 : ℕ) : ℝ)^2 / sin (phi i)) * (hmode m i k * (evalMode m k * sky m j k)) := by
    rw [P, raw_mode, evalMode]
    ring
  rw [sum_real]
  simp_rw [f]
  rw [← mul_sum, stress hg, factor]
  ring

theorem v_pos (hg : Green g) (i : Row m) (j : Axis m) :
    0 < total (m + 2) (V (m + 2) (phi i) (theta j)) :=
  (sumV hg i j).symm ▸ mul_pos (factor_pos i) (hg.bottom_pos _ _)

theorem coord_pair (hg : Green g) (i : Row m) (j : Axis m) :
    let h := total (m + 2) (H (m + 2) (phi i) (theta j))
    let k := total (m + 2) (K (m + 2) (phi i) (theta j))
    let v := total (m + 2) (V (m + 2) (phi i) (theta j))
    coord g i j = h / v ∧ coord g i.rev j = k / v := by
  dsimp only
  rw [sumH hg, sumK hg, sumV hg, coord, coord, bottom_rev, mul_div_mul_left _ _ (factor_pos i).ne',
    mul_div_mul_left _ _ (factor_pos i).ne']
  exact ⟨rfl, rfl⟩

end Fault.Square.Beam

/- Stable exponential formulas for evaluating the mode sums. -/
namespace Fault.Square.Beam
open Grid Finset Real

variable {m n k : ℕ}

def tail (n k : ℕ) (y : ℝ) := exp (-(y * height n k))
def slope (n k : ℕ) := cos (phase n k / 2)

theorem hp (a : 1 ≤ k) (b : k < n) : 0 < height n k := by
  have hn : 0 < n := by omega
  have r := (decay_beta n).pos a b
  unfold height
  positivity

theorem decay_one (a : 1 ≤ k) (b : k < n) : tail n k 1 < 1 := by
  rw [tail, one_mul, exp_lt_one_iff]
  exact neg_neg_of_pos (hp a b)

theorem tailpos (n k : ℕ) (y : ℝ) : 0 < tail n k y := exp_pos _

theorem column_eval (a : 1 ≤ k) (b : k < n) (y : ℝ) :
    column n k (y * n) =
      slope n k * ((tail n k (1 - y) + tail n k 1 * tail n k y) / (1 - tail n k 1 ^ 2)) := by
  have r := hp a b
  have c := (exp_pos (-height n k)).ne'
  have d := (exp_pos (height n k)).ne'
  have e : exp (height n k) * exp (-height n k) = 1 := by
    rw [← exp_add, add_neg_cancel, exp_zero]
  have u : tail n k (1 - y) = exp (-height n k) * exp (y * height n k) := by
    rw [tail, ← exp_add]; congr 1; ring
  rw [column, mul_assoc y, ← height, cosh_eq, sinh_eq, u, slope, tail, one_mul, tail]
  rw [mul_div_assoc', div_div_div_cancel_right₀ (by norm_num : (2 : ℝ) ≠ 0)]
  rw [mul_div_assoc', div_eq_div_iff]
  · linear_combination
      (-(cos (phase n k / 2) * (exp (y * height n k) + exp (-(y * height n k))))) * e
  · exact sub_ne_zero.mpr (ne_of_gt (exp_lt_exp.mpr (by linarith)))
  apply sub_ne_zero.mpr
  simpa only [← exp_nat_mul] using
    (exp_lt_one_iff.mpr (show ((2 : ℕ) : ℝ) * (-height n k) < 0 by norm_num; linarith)).ne'

theorem column_diff (a : 1 ≤ k) (b : k < n) (y : ℝ) :
    column n k ((1 - y) * n) - column n k (y * n) =
      slope n k * ((tail n k y - tail n k (1 - y)) / (1 + tail n k 1)) := by
  have e := decay_one a b
  have p := tailpos n k 1
  have d : 1 - tail n k 1 ^ 2 ≠ 0 := by nlinarith
  rw [column_eval a b, column_eval a b, sub_sub_cancel]
  field_simp
  ring

/- The last row above the middle and the displacement at the middle have simple scaled forms. -/

def mass₀ (n k : ℕ) := (n : ℝ) * sinh (2 * beta n k)

def last (n : ℕ) (x : ℝ) (k : ℕ) :=
  ratio x k * slope n k * (2 * tail n k (1 / 2) * mass₀ n k / (1 + tail n k 1))

def oddLast (n : ℕ) (x : ℝ) (k : ℕ) := sign k * last n x k

theorem at_half (a : 1 ≤ k) (b : k < n) :
    column n k ((1 / 2) * n) =
      slope n k * (tail n k (1 / 2) / (1 - tail n k 1)) := by
  have e := decay_one a b
  have p := tailpos n k 1
  have d : 1 - tail n k 1 ^ 2 ≠ 0 := by nlinarith
  rw [column_eval a b, show (1 : ℝ) - 1 / 2 = 1 / 2 by ring]
  field_simp [sub_ne_zero.mpr e.ne']
  ring

theorem last_step (a : 1 ≤ k) (b : k < n) (x : ℝ) :
    last n x k = n * H n x (1 / 2 - 1 / n) k := by
  have nn : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have v : (n : ℝ)⁻¹ * height n k = 2 * beta n k := by rw [height, inv_mul_cancel_left₀ nn]
  have t : tail n k (1 / 2 - 1 / n) - tail n k (1 - (1 / 2 - 1 / n)) =
      2 * tail n k (1 / 2) * sinh (2 * beta n k) := by
    rw [tail, tail, tail, show (1 : ℝ) - (1 / 2 - 1 / n) = 1 / 2 + 1 / n by ring, sub_mul, add_mul,
      one_div (n : ℝ), v, neg_sub, neg_add, exp_sub, exp_add, exp_neg ((1 / 2) * height n k), sinh_eq]
    ring
  rw [H, raw, raw, ← mul_sub, column_diff a b, t, last, mass₀]
  ring

theorem to_last (n : ℕ) (x : ℝ) :
    total n (last n x) = n * total n (H n x (1 / 2 - 1 / n)) ∧
    total n (oddLast n x) = n * total n (K n x (1 / 2 - 1 / n)) := by
  constructor <;> rw [total, total, series, series, mul_sum] <;> apply sum_congr rfl <;> intro i h <;>
    have d : 1 + i < n := by have := mem_range.mp h; omega
  · exact last_step (by omega) d x
  rw [oddLast, K, last_step (by omega) d]
  ring

theorem last_theta {b : ℕ} (e : m = 2 * b + 1) :
    theta (Rim.cap m (b + 1)) = 1 / 2 ∧ theta (Rim.cap m b) = 1 / 2 - 1 / ((m + 2 : ℕ) : ℝ) := by
  subst m
  simp only [theta, point, Rim.cap, ix_val (show b ≤ 2 * b + 1 + 1 by omega),
    ix_val (show b + 1 ≤ 2 * b + 1 + 1 by omega)]
  constructor <;> push_cast <;> field_simp <;> ring

/- Explicit bounds on the higher frequencies, uniform in the grid size. -/

theorem half_tail (h : 51 ≤ n) (a : 1 ≤ k) (b : k < n) :
    tail n k (1 / 2) ≤ (5 / 11 : ℝ)^k := by
  have e : (11 / 5 : ℝ) ≤ base k := by unfold base; split <;> norm_num
  have f := (pow_le_pow_left₀ (by norm_num) e k).trans (exp_decay h a b)
  rw [tail, show (1 / 2) * height n k = n * beta n k by unfold height; ring, exp_neg,
    show (5 / 11 : ℝ) = (11 / 5 : ℝ)⁻¹ by norm_num, inv_pow]
  simpa only [one_div] using one_div_le_one_div_of_le (by positivity) f

theorem one_tail (h : 51 ≤ n) (a : 1 ≤ k) (b : k < n) :
    tail n k 1 ≤ 1 / 2 := by
  have p : (5 / 11 : ℝ)^k ≤ (5 / 11 : ℝ)^1 :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) a
  have l : tail n k 1 ≤ tail n k (1 / 2) := by
    rw [tail, tail, exp_le_exp]
    linarith only [hp a b]
  exact ((l.trans (half_tail h a b)).trans p).trans (by norm_num)

theorem third_tail (h : 51 ≤ n) (a : 1 ≤ k) (b : k < n) {y : ℝ} (v : 1 / 3 ≤ y) :
    tail n k y ≤ (3 / 5 : ℝ)^k := by
  apply (pow_le_pow_iff_left₀ (tailpos _ _ _).le (by positivity) (by decide : (3 : ℕ) ≠ 0)).mp
  calc
    _ ≤ tail n k (1 / 2)^2 := by
      rw [tail, tail, ← exp_nat_mul, ← exp_nat_mul, exp_le_exp]
      push_cast
      linarith only [mul_le_mul_of_nonneg_right v (hp a b).le]
    _ ≤ ((5 / 11 : ℝ)^k)^2 := pow_le_pow_left₀ (tailpos _ _ _).le (half_tail h a b) _
    _ ≤ _ := by
      rw [← pow_mul, ← pow_mul, Nat.mul_comm k 2, Nat.mul_comm k 3, pow_mul, pow_mul]
      exact pow_le_pow_left₀ (by norm_num) (by norm_num) _

theorem ratio_bound {x : ℝ} (h : 0 < sin x) (k : ℕ) : |ratio x k| ≤ k := by
  rw [ratio, abs_div, abs_of_pos h, div_le_iff₀ h]
  simpa only [abs_of_pos h] using sine_mul k x

theorem slope_bound (n k : ℕ) : |slope n k| ≤ 1 := abs_cos_le_one _

theorem mass_pos (a : 1 ≤ k) (b : k < n) : 0 < mass₀ n k := by
  have t := (decay_beta n).pos a b
  have hn : 0 < n := by omega
  exact mul_pos (Nat.cast_pos.mpr hn) (pos_sinh.mpr (by positivity))

theorem cosh_beta (a : 1 ≤ k) (b : k < n) : cosh (beta n k) ≤ 1 + (phase n k / 2)^2 := by
  have u := (decay_beta n) k a b
  have e := cosh_sq_sub_sinh_sq (beta n k)
  rw [u] at e
  have d := pow_le_pow_left₀ (half_sine_pos a b).le (sin_le (half_pos (phase_pos a b)).le) 2
  nlinarith only [d, e, one_le_cosh (beta n k)]

theorem scale_eq (a : 1 ≤ k) (b : k < n) :
    (n : ℝ) * (phase n k / 2) = k * π / 2 := by
  rw [phase, mul_div_assoc', mul_left_comm, full_phase (by omega)]

/- Scale estimates including the horizontal Laplacian. -/

def freq (n k : ℕ) := 2 * (n : ℝ) * sin (phase n k / 2)

theorem freq_pos (a : 1 ≤ k) (b : k < n) : 0 < freq n k := by
  have hn : 0 < n := by omega
  exact mul_pos (by positivity) (half_sine_pos a b)

theorem freq_le (a : 1 ≤ k) (b : k < n) : freq n k ≤ k * π := by
  have d := mul_le_mul_of_nonneg_left (sin_le (half_pos (phase_pos a b)).le)
    (Nat.cast_nonneg (α := ℝ) n)
  rw [scale_eq a b] at d
  unfold freq; linarith only [d]

theorem freq_bound (a : 1 ≤ k) (b : k < n) : freq n k ≤ 4 * k :=
  (freq_le a b).trans (by linarith only [mul_lt_mul_of_pos_left pi_lt_four (Nat.cast_pos.mpr (show 0 < k from a))])

theorem engine (n k : ℕ) : (n : ℝ)^2 * energy n k = freq n k^2 := by
  have f := cos_two_mul' (phase n k / 2)
  rw [show 2 * (phase n k / 2) = phase n k by ring] at f
  unfold freq energy
  rw [f]
  linear_combination -2 * (n : ℝ)^2 * sin_sq_add_cos_sq (phase n k / 2)

theorem mass_freq (a : 1 ≤ k) (b : k < n) : mass₀ n k = freq n k * cosh (beta n k) := by
  rw [mass₀, freq, sinh_two_mul, (decay_beta n) k a b]
  ring

theorem mass_bound (a : 1 ≤ k) (b : k < n) : mass₀ n k ≤ 8 * k := by
  have e := cosh_sq_sub_sinh_sq (beta n k)
  rw [(decay_beta n) k a b] at e
  have d := pow_le_pow_left₀ (half_sine_pos a b).le (sin_le_one _) 2
  have t : cosh (beta n k) ≤ 2 := by nlinarith only [e, d]
  rw [mass_freq a b]
  exact (mul_le_mul (freq_bound a b) t (cosh_pos _).le (by positivity)).trans (by linarith)

theorem sign_abs (k : ℕ) : |sign k| = 1 := by simp [sign]

theorem raw_bound (h : 51 ≤ n) (a : 1 ≤ k) (b : k < n) {x y : ℝ} (l : 0 < sin x)
    (v : 1 / 3 ≤ y) (u : y ≤ 2 / 3) :
    |raw n x y k| ≤ k * (4 * (3 / 5 : ℝ)^k) := by
  have o := one_tail h a b
  have d := tailpos n k 1
  have e : 1 / 2 ≤ 1 - tail n k 1^2 := by nlinarith
  have p := tailpos n k y
  have q := tailpos n k (1 - y)
  have c : (tail n k (1 - y) + tail n k 1 * tail n k y) / (1 - tail n k 1^2)
      ≤ 4 * (3 / 5 : ℝ)^k := by
    rw [div_le_iff₀ (by linarith only [e] : 0 < 1 - tail n k 1^2)]
    linarith only [third_tail h a b v, third_tail h a b (show 1 / 3 ≤ 1 - y by linarith),
      mul_le_mul_of_nonneg_right o p.le, mul_le_mul_of_nonneg_left e
        (by positivity : 0 ≤ (3 / 5 : ℝ)^k), p]
  rw [raw, column_eval a b, abs_mul, abs_mul, abs_of_pos (div_pos
    (add_pos q (mul_pos d p)) (by linarith only [e]))]
  exact mul_le_mul (ratio_bound l _) ((mul_le_mul_of_nonneg_right (slope_bound _ _)
    (div_pos (add_pos q (mul_pos d p)) (by linarith only [e])).le).trans (by rw [one_mul]; exact c))
    (by have := sub_pos.mpr (show tail n k 1^2 < 1 by linarith); positivity) (by positivity)

/- A common geometric majorant for all six sums. -/

def width (k : ℕ) := (k : ℝ) * (4 * (3 / 5 : ℝ)^k)
def centerCost (k : ℕ) := 40 * (k : ℝ)^3 * (5 / 11 : ℝ)^k
def cost (k : ℕ) := 2 * width k + centerCost k

theorem tailH (h : 51 ≤ n) (a : 1 ≤ k) (b : k < n) {x y : ℝ} (l : 0 < sin x)
    (v : 1 / 3 ≤ y) (u : y ≤ 2 / 3) : |H n x y k| ≤ cost k := by
  have c := raw_bound h a b l (show 1 / 3 ≤ 1 - y by linarith) (by linarith)
  rw [H, cost, width]
  linarith only [abs_sub (raw n x (1 - y) k) (raw n x y k), raw_bound h a b l v u, c,
    show 0 ≤ centerCost k by unfold centerCost; positivity]

theorem tailK (h : 51 ≤ n) (a : 1 ≤ k) (b : k < n) {x y : ℝ} (l : 0 < sin x)
    (v : 1 / 3 ≤ y) (u : y ≤ 2 / 3) : |K n x y k| ≤ cost k := by
  rw [K, abs_mul, sign_abs, one_mul]
  exact tailH h a b l v u

theorem tailV (h : 51 ≤ n) (a : 1 ≤ k) (b : k < n) {x y : ℝ} (l : 0 < sin x)
    (v : 1 / 3 ≤ y) (u : y ≤ 2 / 3) : |V n x y k| ≤ cost k := by
  rw [V, abs_mul]
  have e := abs_add_le (1 : ℝ) (sign k)
  rw [abs_one, sign_abs, one_add_one_eq_two] at e
  exact (mul_le_mul e (raw_bound h a b l v u) (abs_nonneg _) (by norm_num)).trans
    (le_add_of_nonneg_right (show 0 ≤ centerCost k by unfold centerCost; positivity))

theorem from_center (k : ℕ) : centerCost k ≤ cost k :=
  le_add_of_nonneg_left (by unfold width; positivity)

theorem tailP (h : 51 ≤ n) (a : 1 ≤ k) (b : k < n) {x : ℝ} (l : 0 < sin x) :
    |P n x (1 / 2) k| ≤ cost k := by
  apply le_trans _ (from_center _)
  have t := tailpos n k (1 / 2)
  have q := one_tail h a b
  have e : 0 < 1 - tail n k 1 := by linarith
  have z : tail n k (1 / 2) / (1 - tail n k 1) ≤ 2 * (5 / 11 : ℝ)^k := by
    rw [div_le_iff₀ e]
    linarith only [half_tail h a b, mul_le_mul_of_nonneg_left q (by positivity : 0 ≤ (5 / 11 : ℝ)^k)]
  rw [P, engine, raw, at_half a b, abs_mul, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg _),
    abs_of_pos (div_pos t e)]
  have h₁ := pow_le_pow_left₀ (freq_pos a b).le (freq_bound a b) 2
  refine (mul_le_mul h₁ (mul_le_mul (ratio_bound l k) (mul_le_mul (slope_bound _ _) z
    (div_pos t e).le (by norm_num)) (by positivity) (by positivity))
      (by positivity) (by positivity)).trans ?_
  unfold centerCost
  linarith only [show 0 ≤ (k : ℝ)^3 * (5 / 11 : ℝ)^k by positivity]

theorem tailL (h : 51 ≤ n) (a : 1 ≤ k) (b : k < n) {x : ℝ} (l : 0 < sin x) :
    |last n x k| ≤ cost k := by
  apply le_trans _ (from_center _)
  have t := tailpos n k (1 / 2)
  have o := tailpos n k 1
  have c := mass_pos a b
  have z := div_le_self (by positivity : 0 ≤ 2 * tail n k (1 / 2) * mass₀ n k)
    (le_add_of_nonneg_right o.le : 1 ≤ 1 + tail n k 1)
  have v := z.trans (mul_le_mul (mul_le_mul_of_nonneg_left (half_tail h a b)
    (show (0 : ℝ) ≤ 2 by norm_num)) (mass_bound a b) c.le (by positivity))
  rw [last, abs_mul, abs_mul, abs_of_pos (show 0 < 2 * tail n k (1 / 2) * mass₀ n k / (1 + tail n k 1)
    by positivity)]
  refine (mul_le_mul (mul_le_mul (ratio_bound l k) (slope_bound _ _)
    (abs_nonneg _) (by positivity)) v (by positivity) (by positivity)).trans ?_
  have e : (1 : ℝ) ≤ k := by exact_mod_cast a
  unfold centerCost
  linarith only [mul_le_mul_of_nonneg_left e (show 0 ≤ (k : ℝ)^2 * (5 / 11 : ℝ)^k by positivity),
    show 0 ≤ (k : ℝ)^2 * (5 / 11 : ℝ)^k by positivity]

theorem tailO (h : 51 ≤ n) (a : 1 ≤ k) (b : k < n) {x : ℝ} (l : 0 < sin x) :
    |oddLast n x k| ≤ cost k := by
  rw [oddLast, abs_mul, sign_abs, one_mul]
  exact tailL h a b l

/- The first 32 terms suffice with absolute error below one ten-thousandth. -/

theorem step (k : ℕ) (h : 33 ≤ k) : cost (k + 1) ≤ 2 / 3 * cost k := by
  have hk : (33 : ℝ) ≤ k := by exact_mod_cast h
  have p : width (k + 1) ≤ 2 / 3 * width k := by
    simp only [width, pow_succ, Nat.cast_add, Nat.cast_one]
    linarith only [mul_le_mul_of_nonneg_right hk (show 0 ≤ (3 / 5 : ℝ)^k by positivity),
      show 0 ≤ (3 / 5 : ℝ)^k by positivity]
  have q : centerCost (k + 1) ≤ 2 / 3 * centerCost k := by
    have e := pow_le_pow_left₀ (show 0 ≤ (k : ℝ) + 1 by positivity)
      (show (k : ℝ) + 1 ≤ 11 / 10 * k by linarith only [hk]) 3
    simp only [centerCost, pow_succ _ k, Nat.cast_add, Nat.cast_one]
    linarith only [mul_le_mul_of_nonneg_right e (show 0 ≤ (5 / 11 : ℝ)^k by positivity),
      show 0 ≤ (k : ℝ)^3 * (5 / 11 : ℝ)^k by positivity]
  rw [cost, cost]
  linarith only [p, q]

theorem costs (n : ℕ) : series cost 33 n ≤ 1 / 10000 := by
  have h : series cost 33 n ≤ 3 * cost 33 - 3 * cost (33 + n) := by
    induction n with
    | zero => simp [series]
    | succ n ih =>
      rw [series, sum_range_succ, ← Nat.add_assoc 33 n 1]
      rw [series] at ih
      linarith only [ih, step (33 + n) (by omega)]
  have c : 3 * cost 33 ≤ (1 : ℝ) / 10000 := by norm_num [cost, width, centerCost]
  linarith only [h, c, show 0 ≤ cost (33 + n) by unfold cost width centerCost; positivity]

theorem truncate {f : ℕ → ℝ} (h : 51 ≤ n)
    (q : ∀ k, 1 ≤ k → k < n → |f k| ≤ cost k) :
    |total n f - series f 1 32| ≤ 1 / 10000 := by
  have e : total n f = series f 1 32 + series f 33 (n - 33) := by
    rw [total, show n - 1 = 32 + (n - 33) by omega, series, sum_range_add, series, series]
    congr 1
    exact sum_congr rfl fun i _ => by rw [← add_assoc]
  rw [e, add_sub_cancel_left]
  apply le_trans _ (costs (n - 33))
  unfold series
  apply (abs_sum_le_sum_abs _ _).trans
  exact sum_le_sum fun i l => q (33 + i) (by omega) (by have := mem_range.mp l; omega)

end Fault.Square.Beam
