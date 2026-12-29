import GridFault.Odd.Series
import Mathlib.Analysis.SpecialFunctions.Arsinh
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Data.Complex.ExponentialBounds
import Mathlib.Data.Real.Pi.Bounds

/-!
# Mode estimates and boundary dominance
-/

noncomputable section

/- The sine eigenfunctions of a path with both exterior values set to zero. -/
namespace Fault.Square
open Finset

open Grid Real

variable {m n k j : ℕ}

def angle (n : ℕ) := π / (n : ℝ)
def phase (n k : ℕ) := k * angle n
def energy (n k : ℕ) := 2 - 2 * cos (phase n k)

theorem angle_pos (h : 0 < n) : 0 < angle n :=
  div_pos pi_pos (Nat.cast_pos.mpr h)

@[simp] theorem first_phase (n : ℕ) : phase n 1 = angle n := by simp [phase]

theorem full_phase (h : 0 < n) : (n : ℝ) * angle n = π := by
  rw [angle, mul_div_cancel₀ _ (by exact_mod_cast h.ne')]

theorem phase_pos (a : 1 ≤ k) (b : k < n) : 0 < phase n k :=
  mul_pos (Nat.cast_pos.mpr a) (angle_pos (by omega))

theorem phase_lt (b : k < n) : phase n k < π :=
  (mul_lt_mul_of_pos_right (Nat.cast_lt.mpr b) (angle_pos (by omega : 0 < n))).trans_eq
    (full_phase (by omega))

theorem sine_pos (a : 1 ≤ k) (b : k < n) : 0 < sin (phase n k) :=
  sin_pos_of_pos_of_lt_pi (phase_pos a b) (phase_lt b)

theorem half_sine_pos (a : 1 ≤ k) (b : k < n) : 0 < sin (phase n k / 2) :=
  sin_pos_of_pos_of_lt_pi (half_pos (phase_pos a b)) (by linarith [phase_lt b, pi_pos])

theorem sine_end (b : 0 < n) (k : ℕ) : sin ((n : ℝ) * phase n k) = 0 := by
  rw [phase, mul_left_comm, full_phase b, sin_nat_mul_pi]

theorem cosine_energy (a : 1 ≤ k) (b : k < n) : 0 < energy n k := by
  have e := cos_lt_cos_of_nonneg_of_le_pi le_rfl (phase_lt b).le (phase_pos a b)
  rw [cos_zero] at e
  unfold energy
  linarith only [e]

theorem energy_first (a : 1 < k) (b : k < n) : energy n k ≠ energy n 1 := by
  have e := cos_lt_cos_of_nonneg_of_le_pi
    (phase_pos (by decide : 1 ≤ 1) (by omega : 1 < n)).le
    (phase_lt b).le (mul_lt_mul_of_pos_right (Nat.cast_lt.mpr a) (angle_pos (by omega : 0 < n)))
  unfold energy
  exact ne_of_gt (by linarith)

theorem sine_shift (t : ℝ) (a : 1 ≤ j) :
    sin (((j - 1 : ℕ) : ℝ) * t) + sin (((j + 1 : ℕ) : ℝ) * t) = 2 * cos t * sin (j * t) := by
  rw [Nat.cast_sub a, Nat.cast_add, Nat.cast_one, sub_mul, add_mul, one_mul, sin_sub, sin_add]
  ring

def hmode (m) : Grid.Field m m := fun i k => sin (pos i * phase (m + 2) (pos k))
def evalMode (m) (k : Row m) := energy (m + 2) (pos k)

theorem hmode_eigen (i k : Row m) :
    line true (fun z => hmode m z k) i = evalMode m k * hmode m i k := by
  have t := sine_shift (phase (m + 2) (pos k)) (pos_pos i)
  unfold hmode evalMode energy
  rw [line_pos (fun j => sin (j * phase (m + 2) (pos k))) i]
  simp only [sine_end (by omega : 0 < m + 2), Nat.cast_zero, zero_mul, sin_zero,
    ite_self, add_zero, hmode]
  linarith only [t]

theorem hmode_flip (i k : Row m) : hmode m i k = hmode m k i := by
  unfold hmode phase
  rw [mul_left_comm]

theorem hmode_start (k : Row m) : hmode m 0 k = sin (phase (m + 2) (pos k)) := by
  simp [hmode]

theorem first_distinct (i : Row m) (h : i ≠ 0) : evalMode m i ≠ evalMode m 0 := by
  have w : i.val ≠ 0 := by intro e; exact h (Fin.ext e)
  have t : 1 < pos i := by unfold pos; omega
  exact energy_first t (pos_le i)

end Fault.Square

/- Solve the second path after separating variables. The exponent here is half the decay rate. -/
namespace Fault.Square
open Finset

open Grid Real

variable {m n k j : ℕ} {r : ℕ → ℝ}

def Decay (n : ℕ) (r : ℕ → ℝ) :=
  ∀ k, 1 ≤ k → k < n → sinh (r k) = sin (phase n k / 2)
def lengthMode (n : ℕ) (r : ℕ → ℝ) (k : ℕ) := sinh (n * (2 * r k))
def slice (n : ℕ) (r : ℕ → ℝ) (k j : ℕ) :=
  sin (phase n k) * sinh (((n : ℝ) - j) * (2 * r k)) / lengthMode n r k
def vmode (m) (r : ℕ → ℝ) : Grid.Field m m := fun j k =>
  slice (m + 2) r (pos k) (pos j)

theorem pos_sinh {x : ℝ} : 0 < sinh x ↔ 0 < x := by
  rw [sinh_eq, lt_div_iff₀ (show (0 : ℝ) < 2 by norm_num), zero_mul, sub_pos, exp_lt_exp]
  constructor <;> intro e <;> linarith

theorem Decay.pos (h : Decay n r) (a : 1 ≤ k) (b : k < n) : 0 < r k :=
  pos_sinh.mp ((h k a b).symm ▸ half_sine_pos a b)

theorem Decay.length_pos (h : Decay n r) (a : 1 ≤ k) (b : k < n) :
    0 < lengthMode n r k := by
  have e := h.pos a b
  have hn : 0 < n := by omega
  exact pos_sinh.mpr (by positivity)

theorem Decay.identity (h : Decay n r) (a : 1 ≤ k) (b : k < n) :
    energy n k + 2 = 2 * cosh (2 * r k) := by
  have l := cosh_sq_sub_sinh_sq (r k)
  have v : cos (phase n k) = 1 - 2 * sin (phase n k / 2)^2 := by
    have e := cos_two_mul' (phase n k / 2)
    rw [mul_div_cancel₀ _ two_ne_zero] at e
    linarith [sin_sq_add_cos_sq (phase n k / 2)]
  rw [energy, v, cosh_two_mul, ← h _ a b]
  linarith

theorem Decay.start (h : Decay n r) (a : 1 ≤ k) (b : k < n) :
    slice n r k 0 = sin (phase n k) := by
  unfold slice
  rw [Nat.cast_zero, sub_zero]
  exact mul_div_cancel_right₀ _ (h.length_pos a b).ne'

theorem slice_end (n r k) : slice n r k n = 0 := by simp [slice]

theorem Decay.recurs (h : Decay n r) (a : 1 ≤ k) (b : k < n) (l : 1 ≤ j) :
    (energy n k + 2) * slice n r k j = slice n r k (j - 1) + slice n r k (j + 1) := by
  rw [h.identity a b]
  simp only [slice, Nat.cast_sub l, Nat.cast_add, Nat.cast_one]
  rw [show ((n : ℝ) - (j - 1)) * (2 * r k) = ((n : ℝ) - j) * (2 * r k) + 2 * r k by ring,
    show ((n : ℝ) - (j + 1)) * (2 * r k) = ((n : ℝ) - j) * (2 * r k) - 2 * r k by ring,
    sinh_add, sinh_sub]
  ring

theorem Decay.spread (h : Decay (m + 2) r) (j k : Row m) :
    evalMode m k * vmode m r j k + line true (fun z => vmode m r z k) j =
      hmode m 0 k * source m j := by
  unfold vmode evalMode
  rw [line_pos, hmode_start, h.start (pos_pos k) (pos_le k), slice_end]
  have q := h.recurs (pos_pos k) (pos_le k) (pos_pos j)
  unfold source
  split_ifs <;> linarith only [q]

theorem Decay.modes (h : Decay (m + 2) r) : Modes (hmode m) (vmode m r) (evalMode m) where
  symm := hmode_flip
  single := first_distinct
  regular := by rw [hmode_start]; exact sine_pos (pos_pos _) (pos_le _)
  eigen k i := hmode_eigen i k
  spread k j := h.spread j k

end Fault.Square

/- Scaling by the cube of the mesh removes all large powers of the side length. -/
namespace Fault.Square
open Finset

open Grid Real

variable {n m k : ℕ}

def amp (n : ℕ) (r : ℕ → ℝ) (k : ℕ) :=
  sin (phase n k) * sinh (2 * r k) / angle n ^ 2
def wavelength (n k : ℕ) := sin (phase n k) / angle n
def massMode (n : ℕ) (r : ℕ → ℝ) (k : ℕ) :=
  amp n r k * wavelength n k / lengthMode n r k
def leftWave (n : ℕ) (r : ℕ → ℝ) : Wave := fun j k =>
  if Odd k then
    2 * amp n r k * (sin (j * phase n k) / angle n) / lengthMode n r k
  else 0
def stretch (j : ℕ) (x : ℝ) := cosh ((2 * j + 1) * x) / cosh x
def rightWave (n : ℕ) (r : ℕ → ℝ) : Wave := fun j k => massMode n r k * stretch j (r k)
def chordSine (n j : ℕ) := sin (phase n j) / sin (angle n)

theorem reverse_hmode (j k : Row m) :
    hmode m j.rev k = -((-1)^(pos k) * hmode m j k) := by
  have a := (pos_le j).le
  have b := full_phase (by omega : 0 < m + 2)
  unfold hmode
  rw [pos_reverse, Nat.cast_sub a, sub_mul, phase, mul_left_comm (↑(m + 2)) _ (angle _),
    b, sin_nat_mul_pi_sub]

theorem endpoint (r : ℕ → ℝ) (k : Row m) :
    vmode m r (Fin.last m) k =
    sin (phase (m + 2) (pos k)) * sinh (2 * r (pos k)) / lengthMode (m + 2) r (pos k) := by
  unfold vmode slice
  rw [pos_end, show (↑(m + 2) : ℝ) - ↑(m + 1) = 1 by push_cast; ring, one_mul]

theorem wave_left (r : ℕ → ℝ) (hr : Decay (m + 2) r) (j k : Row m) :
    angle (m + 2)^3 * leftWave (m + 2) r (pos j) (pos k) =
      (hmode m j k + hmode m j.rev k) * vmode m r (Fin.last m) k := by
  rw [reverse_hmode, endpoint]
  have a := (angle_pos (by omega : 0 < m + 2)).ne'
  have d := (hr.length_pos (pos_pos k) (pos_le k)).ne'
  unfold leftWave
  split
  · rename_i h
    rw [h.neg_one_pow, amp, hmode]
    field_simp
    ring
  · rename_i h
    have b : Even (pos k) := by rw [Nat.even_iff]; rw [Nat.odd_iff] at h; omega
    rw [b.neg_one_pow]; ring

theorem sinh_diff (x : ℝ) (j : ℕ) :
    sinh (((j : ℝ) + 1) * (2 * x)) - sinh (j * (2 * x)) = sinh (2 * x) * stretch j x := by
  have a := (cosh_pos x).ne'
  rw [show ((j : ℝ) + 1) * (2 * x) = (2 * j + 1) * x + x by ring,
    show (j : ℝ) * (2 * x) = (2 * j + 1) * x - x by ring, sinh_add, sinh_sub, sinh_two_mul, stretch]
  field_simp
  ring

theorem v_step (r : ℕ → ℝ) (j k : Row m) (h : j.rev ≠ 0) :
    vmode m r (prev j.rev) k - vmode m r j.rev k =
      (sin (phase (m + 2) (pos k)) * (sinh (2 * r (pos k)) * stretch (pos j) (r (pos k)))) /
        lengthMode (m + 2) r (pos k) := by
  have c : (↑(m + 2) : ℝ) - ↑(pos j.rev) = ↑(pos j) := by
    rw [pos_reverse, Nat.cast_sub (pos_le j).le]; ring
  have d : (↑(m + 2) : ℝ) - ↑(pos (prev j.rev)) = ↑(pos j) + 1 := by
    rw [pos_before h, Nat.cast_sub (pos_pos _), Nat.cast_one]; linarith
  unfold vmode slice
  rw [d, c, ← sub_div, ← mul_sub, sinh_diff]

theorem wave_right (r : ℕ → ℝ) (hr : Decay (m + 2) r) (j k : Row m) (h : j.succ < j.succ.rev) :
    angle (m + 2)^3 * rightWave (m + 2) r (pos j) (pos k) =
      hmode m 0 k * (vmode m r (prev j.rev) k - vmode m r j.rev k) := by
  have a := (angle_pos (by omega : 0 < m + 2)).ne'
  have g : j.rev ≠ 0 := by
    rw [Fin.lt_def, Fin.val_rev, Fin.val_succ] at h
    rw [Ne, Fin.ext_iff, Fin.val_rev, Fin.val_zero]
    omega
  have d := (hr.length_pos (pos_pos k) (pos_le k)).ne'
  rw [v_step r _ _ g, hmode_start, rightWave, massMode, amp, wavelength]
  field_simp
  ring

end Fault.Square

/- Bounds uniform in the frequency, including the modes close to the cutoff. -/
namespace Fault.Square
open Finset

open Grid Real

variable {n k j : ℕ} {r : ℕ → ℝ}

theorem Decay.amp_pos (h : Decay n r) (a : 1 ≤ k) (b : k < n) : 0 < amp n r k := by
  have s := sine_pos a b
  have q := h.pos a b
  have d := pos_sinh.mpr (show 0 < 2 * r k by positivity)
  have u := angle_pos (by omega : 0 < n)
  unfold amp
  positivity

theorem length_pos (a : 1 ≤ k) (b : k < n) : 0 < wavelength n k :=
  div_pos (sine_pos a b) (angle_pos (by omega))

theorem Decay.mass_pos (h : Decay n r) (a : 1 ≤ k) (b : k < n) : 0 < massMode n r k :=
  div_pos (mul_pos (h.amp_pos a b) (Square.length_pos a b)) (h.length_pos a b)

theorem length_short (a : 1 ≤ k) (b : k < n) : wavelength n k ≤ k := by
  rw [wavelength, div_le_iff₀ (angle_pos (by omega : 0 < n))]
  exact sin_le (phase_pos a b).le

theorem Decay.small_amp (h : Decay n r) (a : 1 ≤ k) (b : k < n) :
    amp n r k ≤ (k : ℝ)^2 := by
  let t := phase n k / 2
  have e : sinh (r k) = sin t := h _ a b
  have w : cos t * cosh (r k) ≤ 1 := by
    have z : (cos t * cosh (r k))^2 = 1 - (sin t ^ 2)^2 := by
      rw [mul_pow, cosh_sq', e, show cos t^2 = 1 - sin t^2 by linarith [sin_sq_add_cos_sq t]]
      ring
    nlinarith only [z, sq_nonneg (sin t ^ 2)]
  have g := angle_pos (by omega : 0 < n)
  rw [amp, div_le_iff₀ (sq_pos_of_pos g)]
  have d : 2 * t = phase n k := by unfold t; ring
  calc
    _ = (2 * sin t)^2 * (cos t * cosh (r k)) := by
        rw [← d, sin_two_mul, sinh_two_mul, e]; ring
    _ ≤ (2 * sin t)^2 := mul_le_of_le_one_right (sq_nonneg _) w
    _ ≤ (2 * t)^2 := by
        have pos := half_sine_pos a b
        apply pow_le_pow_left₀ (mul_nonneg (by norm_num) pos.le)
        exact mul_le_mul_of_nonneg_left (sin_le (half_pos (phase_pos a b)).le) (by norm_num)
    _ = (k : ℝ)^2 * angle n^2 := by rw [d, phase, mul_pow]

theorem sine_mul (k : ℕ) (t : ℝ) : |sin (k * t)| ≤ k * |sin t| := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, sin_add, add_mul, one_mul]
    apply (abs_add_le _ _).trans
    rw [abs_mul, abs_mul]
    exact add_le_add ((mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _)).trans ih)
      (mul_le_of_le_one_left (abs_nonneg _) (abs_cos_le_one _))

theorem chord_pos (l : 1 ≤ j) (b : j < n) : 0 < chordSine n j := by
  exact div_pos (sine_pos l b) (by simpa using sine_pos (by decide : 1 ≤ 1) (by omega : 1 < n))

theorem chord_bend (h : 1 < j) (l : j < n) :
    chordSine n (j - 1) + chordSine n (j + 1) < 2 * chordSine n j := by
  have a : 0 < sin (angle n) := by
    simpa using sine_pos (by decide : 1 ≤ 1) (by omega : 1 < n)
  have b := mul_pos (cosine_energy (by decide : 1 ≤ 1) (by omega : 1 < n))
    (sine_pos (by omega : 1 ≤ j) l)
  rw [energy, first_phase] at b
  rw [chordSine, chordSine, chordSine, ← add_div, ← mul_div_assoc, div_lt_div_iff_of_pos_right a]
  rw [phase, phase, sine_shift _ (by omega)]
  unfold phase at *
  linarith only [b]

end Fault.Square

/- Explicit exponential estimates. Only decimal bounds from the library enter here. -/
namespace Fault.Square
open Finset

open Grid Real

theorem arsinh_bound {u : ℝ} (h : 0 ≤ u) : u - u^3 / 6 ≤ arsinh u := by
  let f : ℝ → ℝ := fun t => arsinh t - (t - t^3 / 6)
  have diff (t : ℝ) : HasDerivAt f ((√(1 + t^2))⁻¹ - (1 - t^2 / 2)) t := by
    have e := (hasDerivAt_arsinh t).sub
      ((hasDerivAt_id' t).sub (((hasDerivAt_id' t).pow 3).div_const 6))
    convert e using 1
    norm_num
    ring
  have inc : Monotone f := by
    apply monotone_of_deriv_nonneg (fun t => (diff t).differentiableAt)
    intro t
    rw [(diff t).deriv, sub_nonneg, ← one_div, le_div_iff₀ (by positivity)]
    have g : √(1 + t^2) ≤ 1 + t^2 / 2 := by
      have a := sq_sqrt (show 0 ≤ 1 + t^2 by positivity)
      nlinarith [sq_nonneg (t^2)]
    rcases le_total 0 (1 - t^2 / 2) with a|a
    · apply (mul_le_mul_of_nonneg_left g a).trans
      nlinarith [sq_nonneg (t^2)]
    · exact (mul_nonpos_of_nonpos_of_nonneg a (sqrt_nonneg _)).trans zero_le_one
  have w := inc h
  simp only [f, arsinh_zero, zero_pow (by decide : (3 : ℕ) ≠ 0), zero_div, sub_zero] at w
  exact sub_nonneg.mp w

theorem exp_three_halves : (89 : ℝ) / 20 ≤ exp (3 / 2) := by
  apply (pow_le_pow_iff_left₀ (by norm_num) (exp_pos _).le (by decide : (2 : ℕ) ≠ 0)).mp
  rw [← exp_nat_mul, show (↑(2 : ℕ) : ℝ) * (3 / 2) =↑(3 : ℕ) * 1 by push_cast; ring, exp_nat_mul]
  exact (show (89 / 20 : ℝ)^2 ≤ 2.71^3 by norm_num).trans
    (pow_le_pow_left₀ (by norm_num) (by linarith only [exp_one_gt_d9]) _)

theorem exp_low : (11 : ℝ) / 5 ≤ exp (4 / 5) := by
  apply (pow_le_pow_iff_left₀ (by norm_num) (exp_pos _).le (by decide : (5 : ℕ) ≠ 0)).mp
  rw [← exp_nat_mul, show (↑(5 : ℕ) : ℝ) * (4 / 5) =↑(4 : ℕ) * 1 by push_cast; ring, exp_nat_mul]
  exact (show (11 / 5 : ℝ)^5 ≤ 2.71^4 by norm_num).trans
    (pow_le_pow_left₀ (by norm_num) (by linarith only [exp_one_gt_d9]) _)

theorem exp_pi_bound : exp π ≤ 24 := by
  have e := add_one_le_exp (-(0.15 : ℝ))
  rw [exp_neg, ← one_div, le_div_iff₀ (exp_pos _)] at e
  have q := pow_le_pow_left₀ (exp_pos 1).le (show exp 1 ≤ 2.72 by linarith [exp_one_lt_d9]) 3
  apply (exp_le_exp.mpr pi_lt_d2.le).trans
  rw [show (3.15 : ℝ) = ↑(3 : ℕ) * 1 + 0.15 by push_cast; ring, exp_add, exp_nat_mul]
  exact (mul_le_mul q (by linarith only [e] : exp 0.15 ≤ 20 / 17) (exp_pos _).le (by norm_num)).trans
    (by norm_num)

theorem sinh_pi_bound : sinh π ≤ 12 := by
  rw [sinh_eq]
  linarith [exp_pi_bound, exp_pos (-π)]

end Fault.Square

/- The small-angle and all-frequency decay estimates. -/
namespace Fault.Square
open Finset

open Grid Real

variable {n k : ℕ}

theorem angle_le (h : 51 ≤ n) : angle n ≤ 0.062 := by
  have e : (51 : ℝ) ≤ n := by exact_mod_cast h
  rw [angle, div_le_iff₀ (by linarith : (0 : ℝ) < n)]
  linarith only [e, pi_lt_d2]

theorem small_sine {x : ℝ} (a : 0 < x) (b : x ≤ 0.062) : 0.99 * x ≤ sin x := by
  have s := mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ a.le b 2) a.le
  linarith only [sin_gt_sub_cube a (by linarith), a, s]

theorem small_decay {x : ℝ} (a : 0 < x) (b : x ≤ 0.31) :
    0.959 * x ≤ arsinh (sin x) := by
  have d := sin_gt_sub_cube a (by linarith)
  have e := sin_pos_of_pos_of_lt_pi a (by linarith [pi_gt_d2])
  have s := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ a.le b 2) a.le
  have q := pow_le_pow_left₀ e.le (sin_le a.le) 3
  linarith only [arsinh_bound e.le, d, s, q, a]

theorem all_decay {x : ℝ} (a : 0 < x) (b : x ≤ π / 2) :
    4 / 5 * (2 / π * x) ≤ arsinh (sin x) := by
  have d := mul_le_sin a.le b
  have e := sin_pos_of_pos_of_lt_pi a (by linarith [pi_pos])
  have s := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ e.le (sin_le_one x) 2) e.le
  linarith only [arsinh_bound e.le, d, s, e]

def beta (n k : ℕ) := arsinh (sin (phase n k / 2))

theorem decay_beta (n : ℕ) : Decay n (beta n) :=
  fun _ _ _ => sinh_arsinh _

theorem exp_decay (h : 51 ≤ n) (lo : 1 ≤ k) (hi : k < n) :
    base k ^ k ≤ exp (n * beta n k) := by
  have a := half_pos (phase_pos lo hi)
  have v : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have p : (n : ℝ) * (phase n k / 2) = k * π / 2 := by
    rw [phase, mul_div_assoc', mul_left_comm, full_phase (by omega)]
  rw [base, beta]
  split
  next e =>
    have kl : (k : ℝ) ≤ 10 := by exact_mod_cast e
    have t : phase n k / 2 ≤ 0.31 := by
      unfold phase
      have g := mul_le_mul kl (angle_le h) (angle_pos (by omega : 0 < n)).le (by norm_num)
      linarith only [g]
    apply (pow_le_pow_left₀ (by norm_num) exp_three_halves k).trans
    rw [← exp_nat_mul, exp_le_exp]
    have c := mul_le_mul_of_nonneg_left (small_decay a t) v.le
    rw [mul_left_comm _ _ (phase n k / 2), p] at c
    linarith only [c, mul_le_mul_of_nonneg_left pi_gt_d2.le (Nat.cast_nonneg (α := ℝ) k),
      Nat.cast_nonneg (α := ℝ) k]
  next =>
    apply (pow_le_pow_left₀ (by norm_num) exp_low k).trans
    rw [← exp_nat_mul, exp_le_exp]
    have c := mul_le_mul_of_nonneg_left (all_decay a (by linarith only [phase_lt hi])) v.le
    rw [mul_left_comm _ (4 / 5) _, mul_left_comm _ (2 / π) _, p] at c
    apply le_trans _ c
    exact le_of_eq (by have := pi_pos; field_simp; ring)

end Fault.Square

/- Discrete convexity and endpoint estimates for the hyperbolic factor. -/
namespace Fault.Square
open Finset

open Grid Real

variable {n b j : ℕ} {x : ℝ}

theorem stretch_first (x : ℝ) : stretch 1 x = 1 + 4 * sinh x ^ 2 := by
  have h := (cosh_pos x).ne'
  unfold stretch
  rw [div_eq_iff h, show (2 * (↑(1 : ℕ) : ℝ) + 1) * x = 2 * x + x by push_cast; ring, cosh_add, cosh_two_mul,
    cosh_sq', sinh_two_mul]
  ring

theorem stretch_bend (x : ℝ) (l : 1 ≤ j) :
    2 * stretch j x ≤ stretch (j - 1) x + stretch (j + 1) x := by
  have c := mul_le_mul_of_nonneg_left (one_le_cosh (2 * x))
    (cosh_pos ((2 * j + 1) * x)).le
  unfold stretch
  rw [← mul_div_assoc, ← add_div]
  apply div_le_div_of_nonneg_right _ (cosh_pos _).le
  rw [Nat.cast_sub l, Nat.cast_add, Nat.cast_one,
    show (2 * ((j : ℝ) - 1) + 1) * x = (2 * j + 1) * x - 2 * x by ring,
    show (2 * ((j : ℝ) + 1) + 1) * x = (2 * j + 1) * x + 2 * x by ring, cosh_sub, cosh_add]
  linarith only [c]

theorem stretch_bound (e : n = 2 * b + 3) (q : 0 < x) :
    stretch b x ≤ cosh (n * x) := by
  have a : 2 * (b : ℝ) + 1 ≤ n := by exact_mod_cast (by omega : 2 * b + 1 ≤ n)
  apply (div_le_self (cosh_pos _).le (one_le_cosh _)).trans
  rw [cosh_le_cosh, abs_of_pos (by positivity), abs_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_right a q.le

theorem end_bound {a : ℝ} (e : n = 2 * b + 3) (q : 0 < x) (ha : 0 ≤ a) :
    a / sinh (n * (2 * x)) * stretch b x ≤ a / (exp (n * x) - (exp (n * x))⁻¹) := by
  have hn : 0 < n := by omega
  have p := sinh_pos_iff.mpr (show 0 < (n : ℝ) * x by positivity)
  have c := (cosh_pos ((n : ℝ) * x)).ne'
  have d : 0 < sinh (n * (2 * x)) := sinh_pos_iff.mpr (by positivity)
  have t : exp (n * x) - (exp (n * x))⁻¹ = 2 * sinh (n * x) := by rw [sinh_eq, exp_neg]; ring
  apply (mul_le_mul_of_nonneg_left (stretch_bound e q) (div_nonneg ha d.le)).trans
  rw [t, show (n : ℝ) * (2 * x) = 2 * (n * x) by ring, sinh_two_mul]
  exact le_of_eq (by field_simp; ring)

end Fault.Square

/- Strictly positive margin in the fundamental mode. -/
namespace Fault.Square
open Finset

open Grid Real

variable {n b k : ℕ} {r : ℕ → ℝ}

theorem angle_sine (h : 51 ≤ n) : 0 < sin (angle n) := by
  simpa using sine_pos (by decide : 1 ≤ 1) (by omega : 1 < n)

theorem chord_endpoint (h : 51 ≤ n) (e : n = 2 * b + 3) : 16 ≤ chordSine n b := by
  have nb : (n : ℝ) = 2 * (b : ℝ) + 3 := by exact_mod_cast e
  have d : phase n b = π / 2 - 3 * angle n / 2 := by
    have q := full_phase (by omega : 0 < n)
    rw [nb] at q
    unfold phase
    linarith only [q]
  have a := angle_pos (by omega : 0 < n)
  have c := angle_le h
  have t : 3 * angle n / 2 ≤ 0.093 := by linarith only [c]
  have z := pow_le_pow_left₀ (by positivity) t 2
  rw [chordSine, d, sin_pi_div_two_sub, le_div_iff₀ (angle_sine h)]
  linarith only [z, one_sub_sq_div_two_le_cos (x := 3 * angle n / 2), sin_le a.le, c]

theorem Decay.first_den (hr : Decay n r) (h : 51 ≤ n) : lengthMode n r 1 ≤ 12 := by
  have d := hr 1 le_rfl (by omega)
  rw [first_phase] at d
  have a := angle_pos (by omega : 0 < n)
  have s := self_le_sinh_iff.mpr (hr.pos le_rfl (by omega : 1 < n)).le
  rw [d] at s
  apply le_trans _ sinh_pi_bound
  rw [lengthMode, sinh_le_sinh]
  calc
    _ ≤ (n : ℝ) * angle n := mul_le_mul_of_nonneg_left
      (by linarith only [s, sin_le (half_pos a).le]) (Nat.cast_nonneg _)
    _ = π := full_phase (by omega)

theorem Decay.first_mass (hr : Decay n r) (h : 51 ≤ n) : 2 / 25 ≤ massMode n r 1 := by
  have a := angle_pos (by omega : 0 < n)
  have t := angle_le h
  have s := small_sine a t
  have c := small_sine (half_pos a) (by linarith)
  have u : 0.99 * angle n ≤ sinh (2 * r 1) := by
    have d := hr 1 le_rfl (by omega)
    rw [first_phase] at d
    rw [sinh_two_mul, d]
    exact le_trans (by linarith only [c] : 0.99 * angle n ≤ 2 * sin (angle n / 2))
      (le_mul_of_one_le_right (by linarith only [c, a]) (one_le_cosh _))
  have v : 0.99 ≤ wavelength n 1 := by
    rwa [wavelength, first_phase, le_div_iff₀ a]
  have w : 0.99^2 ≤ amp n r 1 := by
    rw [amp, first_phase, le_div_iff₀ (by positivity), ← mul_pow, pow_two]
    exact mul_le_mul s u (by positivity) (angle_sine h).le
  rw [massMode, le_div_iff₀ (hr.length_pos le_rfl (by omega : 1 < n))]
  exact le_trans (by linarith only [hr.first_den h] :
      2 / 25 * lengthMode n r 1 ≤ 0.99^2 * 0.99)
    (mul_le_mul w v (by norm_num) (hr.amp_pos le_rfl (by omega : 1 < n)).le)

theorem Decay.width (hr : Decay n r) (h : 51 ≤ n) (lo : 1 ≤ k) (hi : k < n) :
    stretch 1 (r k) ≤ wide k := by
  rw [stretch_first, hr k lo hi, wide]
  split
  · have a := half_sine_pos lo hi
    have z := pow_le_pow_left₀ a.le (sin_le (half_pos (phase_pos lo hi)).le) 2
    apply le_trans (add_le_add_left (mul_le_mul_of_nonneg_left z (by norm_num : (0 : ℝ) ≤ 4)) 1)
    rw [phase, div_pow, mul_pow]
    have t := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (angle_pos (by omega : 0 < n)).le (angle_le h) 2)
      (sq_nonneg (k : ℝ))
    linarith only [t, sq_nonneg (k : ℝ)]
  · linarith only [pow_le_pow_left₀ (half_sine_pos lo hi).le
      (sin_le_one (phase n k / 2)) 2]

end Fault.Square

/- Mode estimates with explicit rational costs. -/
namespace Fault.Square
open Finset

open Grid Real

variable {n b j k : ℕ}

theorem exp_bound (h : 51 ≤ n) (lo : 1 ≤ k) (hi : k < n) :
    (base k ^ k)^2 ≤ 101 / 50 * lengthMode n (beta n) k := by
  rw [lengthMode, sinh_eq, exp_neg, show (n : ℝ) * (2 * beta n k) =↑(2 : ℕ) * (n * beta n k)
    by push_cast; ring, exp_nat_mul]
  exact den_first lo (exp_decay h lo hi)

theorem angle_ratio (lo : 1 ≤ j) (hi : j < n) (k : ℕ) :
    -(k : ℝ) * chordSine n j ≤ sin (j * phase n k) / angle n := by
  have a := sine_pos lo hi
  have q := sine_mul k (phase n j)
  rw [abs_of_pos a, show (k : ℝ) * phase n j = j * phase n k by unfold phase; ring] at q
  have v : 0 < sin (angle n) := by
    simpa using sine_pos (by decide : 1 ≤ 1) (by omega : 1 < n)
  have d := angle_pos (by omega : 0 < n)
  rw [chordSine, neg_mul, ← mul_div_assoc, ← neg_div]
  calc
    _ ≤ -((k : ℝ) * sin (phase n j)) / angle n := by
      rw [neg_div, neg_div, neg_le_neg_iff]
      exact div_le_div_of_nonneg_left (by positivity) v (sin_le d.le)
    _ ≤ _ := div_le_div_of_nonneg_right (abs_le.mp q).1 d.le

theorem lower_wave (h : 51 ≤ n) (a : 1 ≤ j) (b : j < n) (lo : 1 ≤ k) (hi : k < n) :
    -(2 * chordSine n j) * early k ≤ leftWave n (beta n) j k := by
  have u := decay_beta n
  have v := chord_pos a b
  rw [leftWave]
  split
  · exact cost_high v (u.amp_pos lo hi).le (u.small_amp lo hi)
      (angle_ratio a b k) (u.length_pos lo hi) (exp_bound h lo hi)
  · exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (early_pos lo).le

theorem upper_end (h : 51 ≤ n) (e : n = 2 * b + 3) (lo : 1 ≤ k) (hi : k < n) :
    rightWave n (beta n) b k ≤ late k := by
  have u := decay_beta n
  have d := den_last lo (exp_decay h lo hi)
  have t : 0 < exp (n * beta n k) - (exp (n * beta n k))⁻¹ := by
    linarith only [d, base_pow lo]
  exact (end_bound e (u.pos lo hi)
    (mul_nonneg (u.amp_pos lo hi).le (length_pos lo hi).le)).trans
    (cost_bottom (length_pos lo hi).le (u.small_amp lo hi) (length_short lo hi) t d)

end Fault.Square

/- Uniform boundary estimate for odd sides of length at least 51. -/
namespace Fault.Square
open Finset

open Grid Real

variable {n b m : ℕ}

theorem wave_bounds (h : 51 ≤ n) (e : n = 2 * b + 3) :
    Bounds n b (massMode n (beta n) 1) (chordSine n)
      (leftWave n (beta n)) (rightWave n (beta n)) := by
  have u := decay_beta n
  have p := (angle_sine h).ne'
  refine ⟨h, by omega, u.first_mass h, ?_, chord_endpoint h e,
    fun _ l _ => chord_pos l (by omega), fun _ l _ => chord_bend l (by omega),
    ?_, ?_, fun _ _ l _ r s => lower_wave h l (by omega) (by omega) s, ?_, ?_,
    fun _ => upper_end h e, ?_⟩
  · rw [chordSine, first_phase, div_self p]
  · intro j _ _
    rw [leftWave, if_pos (by exact odd_one), massMode, wavelength, chordSine, first_phase, phase]
    have d := (u.length_pos le_rfl (by omega : 1 < n)).ne'
    have a := (angle_pos (by omega : 0 < n)).ne'
    field_simp [p, d, a]
    ring
  · intro j _ _
    rw [leftWave, if_neg (by simp : ¬ Odd (2 : ℕ))]
  · have v := u.width h le_rfl (by omega : 1 < n)
    norm_num [wide] at v
    rw [rightWave, mul_comm]
    exact mul_le_mul_of_nonneg_right (by linarith only [v]) (u.mass_pos le_rfl (by omega : 1 < n)).le
  · intro k a c
    have z : 1 ≤ k := by omega
    exact (mul_le_mul_of_nonneg_left (u.width h z c) (u.mass_pos z c).le).trans
      (cost_top (length_pos z c).le (u.small_amp z c) (length_short z c)
        (u.length_pos z c) (exp_bound h z c))
  · intro j k a _ lo hi
    have q := mul_le_mul_of_nonneg_left (stretch_bend (beta n k) (by omega : 1 ≤ j))
      (u.mass_pos lo hi).le
    rw [mul_add, mul_left_comm _ 2] at q
    exact q

theorem boundary_large {s : Field m m} (hs : Kernel true s)
    (e : m % 2 = 1) (lo : 51 ≤ m + 2) : BoundaryGap s := by
  let r := beta (m + 2)
  have d : Decay (m + 2) r := decay_beta _
  have b := wave_bounds lo (b := m / 2) (by omega)
  exact d.modes.gap hs (by omega) (pow_pos (angle_pos (by omega : 0 < m + 2)) 3) b
    (fun j _ k => wave_left r d j k) (fun j u k => wave_right r d j k u)

end Fault.Square
