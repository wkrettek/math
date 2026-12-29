import GridFault.Odd.Decay

/-!
# Certified bounds on a finite sum of modes
-/

noncomputable section

/- Range reduction and 24 squarings enclose exp(-x) using a quadratic remainder. -/
namespace Fault.Enclose

open Real

def square (a : Span) : Span :=
  ⟨(max 0 a.lo)^2 / den, ceilQ (a.hi^2) den⟩

theorem Covers.square {a : Span} {x : ℝ} (h : Covers a x) (e : 0 ≤ x) :
    Covers (Enclose.square a) (x * x) := by
  have p : 0 ≤ read (max 0 a.lo) := div_nonneg (Int.cast_nonneg.mpr (le_max_left ..)) den_pos.le
  have q : read (max 0 a.lo) ≤ x := by
    rcases le_total 0 a.lo with r|r
    · rw [max_eq_right r]; exact h.1
    rw [max_eq_left r]; simpa [read] using e
  have l := (product (max 0 a.lo) (max 0 a.lo)).1.trans (mul_self_le_mul_self p q)
  have u := (mul_self_le_mul_self e h.2).trans (product a.hi a.hi).2
  simp only [Enclose.square, Covers, pow_two]
  exact ⟨l, u⟩

def iterate (a : Span) : ℕ → Span
  | 0 => a
  | n + 1 => square (iterate a n)

theorem iterate_covers {a : Span} {x : ℝ} (h : Covers a (exp x)) (n : ℕ) :
    Covers (iterate a n) (exp ((2 : ℝ)^n * x)) := by
  induction n with
  | zero => simpa [iterate] using h
  | succ n ih =>
    rw [iterate, pow_succ, show (2 : ℝ)^n * 2 * x = 2^n * x + 2^n * x by ring, exp_add]
    exact ih.square (exp_pos _).le

def negativeExp (a : Span) :=
  let s := a * band 1 1 (2^24)
  let r := s * s
  iterate (whole 1 - s + hull (-r) r) 24

theorem Covers.exp {a : Span} {x : ℝ} (h : Covers a x) (l : 0 ≤ x) (u : x ≤ 128) :
    Covers (negativeExp a) (Real.exp (-x)) := by
  let y := x * (1 / 2^24)
  have q : abs (-y) ≤ 1 := by rw [abs_neg, abs_le]; unfold y; constructor <;> linarith
  have e := abs_le.mp (abs_exp_sub_one_sub_id_le q)
  rw [neg_sq, pow_two] at e
  have b : Covers (a * band 1 1 (2^24)) y :=
    h.mul (cover_band (by decide) (by norm_num) (by norm_num))
  have c := b.mul b
  have v : Covers (hull (-(a * band 1 1 (2^24) * (a * band 1 1 (2^24))))
      (a * band 1 1 (2^24) * (a * band 1 1 (2^24)))) (Real.exp (-y) - 1 - (-y)) :=
    ⟨(c.neg.left _).1.trans e.1, e.2.trans (c.right _).2⟩
  have z := (one.sub b).add v
  rw [show 1 - y + (Real.exp (-y) - 1 - (-y)) = Real.exp (-y) by ring] at z
  have w := iterate_covers z 24
  rw [show (2 : ℝ)^24 * (-y) = -x by unfold y; ring] at w
  exact w

end Fault.Enclose

/- Propagate the sine quotient by its three-term recurrence, including the sign of the reflected term. -/
namespace Fault.Enclose

open Real Square.Beam

def interval (l u : Span) : Span := ⟨l.lo, u.hi⟩

theorem between {a b : Span} {x y t : ℝ} (p : Covers a x) (q : Covers b y)
    (l : x ≤ t) (h : t ≤ y) : Covers (interval a b) t := ⟨p.1.trans l, h.trans q.2⟩

def integer (i : ℕ) := whole i
def half := band 1 1 2
def alt (k : ℕ) := whole (-(-1 : ℤ)^k)

theorem lit (i : ℕ) : Covers (integer i) i := by simpa only [Int.cast_natCast] using point (i : ℤ)

theorem half_ok : Covers half (1 / 2) := cover_band (by decide) (by norm_num) (by norm_num)

theorem alt_ok (k : ℕ) : Covers (alt k) (sign k) := by
  simpa only [sign, Int.cast_neg, Int.cast_pow, Int.cast_one] using point (-(-1 : ℤ)^k)

def pair (c : Span) : ℕ → Span × Span
  | 0 => (whole 0, whole 1)
  | k + 1 => let h := pair c k; (h.2, c * h.2 - h.1)
def harmonic (c : Span) (k : ℕ) := (pair c k).1

theorem pair_ok {x : ℝ} (a : 0 < sin x) {c : Span} (u : Covers c (2 * cos x)) (k : ℕ) :
    Covers (pair c k).1 (ratio x k) ∧ Covers (pair c k).2 (ratio x (k + 1)) := by
  induction k with
  | zero => simpa [pair, ratio, div_self a.ne'] using And.intro zero one
  | succ k ih =>
    refine ⟨ih.2, ?_⟩
    have e : ratio x (k + 2) = 2 * cos x * ratio x (k + 1) - ratio x k := by
      have h := Square.sine_shift x (show 1 ≤ k + 1 by omega)
      rw [Nat.add_sub_cancel] at h
      unfold ratio
      rw [← mul_div_assoc, ← sub_div, ← h]
      ring
    rw [e]
    exact (u.mul ih.2).sub ih.1

theorem harmonic_ok {x : ℝ} (a : 0 < sin x) {c : Span} (u : Covers c (2 * cos x)) (k : ℕ) :
    Covers (harmonic c k) (ratio x k) := (pair_ok a u k).1

end Fault.Enclose

/- Uniform short-angle bounds for frequencies 1 through 32. -/
namespace Fault.Square.Beam
open Grid Finset Real

variable {m n k : ℕ}

def radius (k : ℕ) := (k : ℝ) * (1048 / 100000)
def level (k : ℕ) := 1 - (radius k * radius k) * (1 / 2)

theorem rad_le (a : k ≤ 32) : radius k ≤ 1 := by
  have e : (k : ℝ) ≤ 32 := by exact_mod_cast a
  unfold radius; linarith

theorem angle_bound (n : ℕ) (h : 150 ≤ n) : angle n ≤ 2 * (1048 / 100000) := by
  have e : (150 : ℝ) ≤ n := by exact_mod_cast h
  rw [angle, div_le_iff₀ (by linarith only [e] : (0 : ℝ) < n)]
  linarith only [e, pi_lt_d6]

theorem rad (h : 150 ≤ n) (k : ℕ) : phase n k / 2 ≤ radius k := by
  unfold phase radius
  linarith only [mul_le_mul_of_nonneg_left (angle_bound n h) (Nat.cast_nonneg (α := ℝ) k)]

theorem cosine_bound {x : ℝ} (a : 0 ≤ x) : 1 - x^2 / 2 ≤ cos x := by
  have p := abs_sin_le_abs (x := x / 2)
  rw [abs_of_nonneg (by positivity : 0 ≤ x / 2)] at p
  have t := pow_le_pow_left₀ (abs_nonneg _) p 2
  rw [sq_abs] at t
  have c := cos_two_mul' (x / 2)
  rw [show 2 * (x / 2) = x by ring] at c
  linarith only [c, t, sin_sq_add_cos_sq (x / 2)]

theorem slope_lo (h : 150 ≤ n) (a : 1 ≤ k) (b : k ≤ 32) :
    level k ≤ slope n k := by
  have e := (half_pos (phase_pos a (by omega : k < n))).le
  unfold level slope
  linarith only [cosine_bound e, pow_le_pow_left₀ e (rad h k) 2]

theorem height_lo (h : 150 ≤ n) (a : 1 ≤ k) (b : k ≤ 32) :
    k * π * level k ≤ height n k := by
  let x := phase n k / 2
  have e : 0 < x := half_pos (phase_pos a (by omega))
  have u : x ≤ radius k := rad h k
  have p := sin_gt_sub_cube e (u.trans (rad_le b))
  have v : 0 ≤ sin x := (half_sine_pos a (by omega)).le
  have s := pow_le_pow_left₀ v (sin_le e.le) 3
  have g := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ e.le u 2) e.le
  have l : x * level k ≤ beta n k := by
    change x * level k ≤ arsinh (sin x)
    unfold level
    linarith only [p, s, arsinh_bound v, g, show 0 ≤ x^3 by positivity]
  have q := mul_le_mul_of_nonneg_left l (Nat.cast_nonneg (α := ℝ) n)
  rw [← mul_assoc, show (n : ℝ) * x = k * π / 2 from scale_eq a (by omega)] at q
  unfold height
  linarith only [q]

theorem height_le (a : 1 ≤ k) (b : k < n) : height n k ≤ k * π := by
  have e := self_le_sinh_iff.mpr ((decay_beta n).pos a b).le
  rw [decay_beta n k a b] at e
  have z := mul_le_mul_of_nonneg_left (e.trans (sin_le (half_pos (phase_pos a b)).le))
    (Nat.cast_nonneg (α := ℝ) n)
  rw [scale_eq a b] at z
  unfold height
  linarith only [z]

theorem freq_lo (h : 150 ≤ n) (a : 1 ≤ k) (b : k ≤ 32) :
    k * π * level k ≤ freq n k := by
  have e := self_le_sinh_iff.mpr ((decay_beta n).pos a (by omega)).le
  rw [decay_beta n k a (by omega)] at e
  apply (height_lo h a b).trans
  unfold height freq
  linarith only [mul_le_mul_of_nonneg_left e (Nat.cast_nonneg (α := ℝ) n)]

theorem mass_lo (h : 150 ≤ n) (a : 1 ≤ k) (b : k ≤ 32) :
    k * π * level k ≤ mass₀ n k := by
  rw [mass_freq a (by omega)]
  exact (freq_lo h a b).trans (le_mul_of_one_le_right
    (freq_pos a (by omega)).le (one_le_cosh _))

theorem mass_hi (h : 150 ≤ n) (a : 1 ≤ k) (b : k ≤ 32) :
    mass₀ n k ≤ k * π * (1 + radius k * radius k) := by
  have e := (half_pos (phase_pos a (by omega : k < n))).le
  rw [mass_freq a (by omega)]
  apply mul_le_mul (freq_le a (by omega)) _ (cosh_pos _).le (by positivity)
  linarith only [cosh_beta a (by omega : k < n), pow_le_pow_left₀ e (rad h k) 2]

end Fault.Square.Beam

/- Integer bounds for the length, attenuation, angle and Laplacian of each retained mode. -/
namespace Fault.Enclose

open Real Square Square.Beam

def piBox := band 314159 314160 100000
def angleBox (k : ℕ) := integer k * piBox
def radBox (k : ℕ) := integer k * band 1048 1048 100000
def levelBox (k : ℕ) := whole 1 - (radBox k * radBox k) * half
def slopeBox (k : ℕ) := interval (levelBox k) (whole 1)
def lengthBox (k : ℕ) := interval (angleBox k * levelBox k) (angleBox k)
def massBox (k : ℕ) := interval (angleBox k * levelBox k)
    (angleBox k * (whole 1 + radBox k * radBox k))
def energyBox (k : ℕ) := interval (whole 0) (angleBox k * angleBox k)
def expo (k : ℕ) (y : Span) := negativeExp (y * lengthBox k)

theorem pi_ok : Covers piBox π := by
  apply cover_band (by decide)
  · norm_num; linarith only [pi_gt_d6]
  norm_num; linarith only [pi_lt_d6]

theorem angle_ok (k : ℕ) : Covers (angleBox k) (k * π) := (lit _).mul pi_ok

theorem rad_ok (k : ℕ) : Covers (radBox k) (radius k) :=
  (lit _).mul (cover_band (by decide) (by norm_num) (by norm_num))

theorem level_ok (k : ℕ) : Covers (levelBox k) (level k) :=
  one.sub (((rad_ok k).mul (rad_ok k)).mul half_ok)

variable {n k : ℕ} (h : 150 ≤ n) (a : 1 ≤ k) (b : k ≤ 32)
include h a b

theorem slope_ok : Covers (slopeBox k) (slope n k) :=
  between (level_ok k) one (slope_lo h a b) (cos_le_one _)

theorem length_ok : Covers (lengthBox k) (height n k) :=
  between ((angle_ok _).mul (level_ok k)) (angle_ok k) (height_lo h a b) (height_le a (by omega))

theorem mass_ok : Covers (massBox k) (mass₀ n k) :=
  between ((angle_ok _).mul (level_ok k)) ((angle_ok _).mul
    (one.add ((rad_ok k).mul (rad_ok k)))) (mass_lo h a b) (mass_hi h a b)

theorem energy_ok : Covers (energyBox k) ((n : ℝ)^2 * Square.energy n k) := by
  rw [engine, pow_two]
  exact between zero ((angle_ok k).mul (angle_ok k)) (mul_self_nonneg _)
    (mul_self_le_mul_self (freq_pos a (by omega)).le (freq_le a (by omega)))

theorem expo_ok {y : ℝ} {u : Span} (e : Covers u y) (l : 0 ≤ y) (r : y ≤ 1) :
    Covers (expo k u) (tail n k y) := by
  have m := hp a (by omega : k < n)
  have d : (k : ℝ) ≤ 32 := by exact_mod_cast b
  apply Covers.exp (e.mul (length_ok h a b)) (mul_nonneg l m.le)
  exact (mul_le_of_le_one_left m.le r).trans ((height_le a (by omega)).trans
    (by linarith only [d, mul_lt_mul_of_pos_left pi_lt_four (Nat.cast_pos.mpr a)]))

end Fault.Enclose

/- Intervals for the side currents, the reflected side and the displacement at the center. -/
namespace Fault.Enclose

open Real Square.Beam

def hBox (c y : Span) (k : ℕ) :=
  let t := expo k (whole 1)
  let z := expo k y
  let w := expo k (whole 1 - y)
  harmonic c k * (slopeBox k * quotient (z - w) (whole 1 + t))
def kBox (c y : Span) (k : ℕ) := alt k * hBox c y k
def vBox (c y : Span) (k : ℕ) :=
  let t := expo k (whole 1)
  let z := expo k y
  let w := expo k (whole 1 - y)
  (whole 1 + alt k) * (harmonic c k * (slopeBox k *
    quotient (w + t * z) (whole 1 - t * t)))
def middleBox (c : Span) (k : ℕ) :=
  harmonic c k * (slopeBox k * quotient (expo k half) (whole 1 - expo k (whole 1)))
def vMid (c : Span) (k : ℕ) := (whole 1 + alt k) * middleBox c k
def pMid (c : Span) (k : ℕ) := energyBox k * middleBox c k
def lBox (c : Span) (k : ℕ) := harmonic c k * slopeBox k *
    quotient (whole 2 * expo k half * massBox k) (whole 1 + expo k (whole 1))
def oBox (c : Span) (k : ℕ) := alt k * lBox c k

variable {n k : ℕ} {c y : Span} {x t : ℝ}
  (h : 150 ≤ n) (a : 1 ≤ k) (b : k ≤ 32)
  (p : 0 < sin x) (s : Covers c (2 * cos x))
  (q : Covers y t) (l : 1 / 3 ≤ t) (u : t ≤ 2 / 3)
include h a b p s q l u

theorem h_ok : Covers (hBox c y k) (H n x t k) := by
  have e := expo_ok h a b one (by norm_num) le_rfl
  have f := expo_ok h a b q (by linarith) (by linarith)
  have g := expo_ok h a b (one.sub q) (by linarith) (by linarith)
  rw [H, raw, raw, ← mul_sub, column_diff a (by omega)]
  exact (harmonic_ok p s k).mul ((slope_ok h a b).mul
    ((f.sub g).div (one.add e) (by linarith only [tailpos n k 1])))

theorem k_ok : Covers (kBox c y k) (K n x t k) :=
  (alt_ok _).mul (h_ok h a b p s q l u)

theorem v_ok : Covers (vBox c y k) (V n x t k) := by
  have e := expo_ok h a b one (by norm_num) le_rfl
  have f := expo_ok h a b q (by linarith) (by linarith)
  have g := expo_ok h a b (one.sub q) (by linarith) (by linarith)
  have d := one_tail (by omega : 51 ≤ n) a (by omega)
  rw [V, raw, column_eval a (by omega), pow_two]
  exact (one.add (alt_ok _)).mul ((harmonic_ok p s k).mul ((slope_ok h a b).mul
    ((g.add (e.mul f)).div (one.sub (e.mul e)) (by nlinarith only [d, tailpos n k 1]))))

omit q l u in
theorem middle_ok : Covers (middleBox c k) (raw n x (1 / 2) k) := by
  have e := expo_ok h a b one (by norm_num) le_rfl
  have f := expo_ok h a b half_ok (by norm_num) (by norm_num)
  rw [raw, at_half a (by omega)]
  exact (harmonic_ok p s k).mul ((slope_ok h a b).mul
    (f.div (one.sub e) (by linarith only [one_tail (by omega : 51 ≤ n) a (by omega)])))

omit q l u in
theorem vm_ok : Covers (vMid c k) (V n x (1 / 2) k) :=
  (one.add (alt_ok _)).mul (middle_ok h a b p s)

omit q l u in
theorem pm_ok : Covers (pMid c k) (P n x (1 / 2) k) :=
  (energy_ok h a b).mul (middle_ok h a b p s)

omit q l u in
theorem last_ok : Covers (lBox c k) (last n x k) := by
  have e := expo_ok h a b one (by norm_num) le_rfl
  have f := expo_ok h a b half_ok (by norm_num) (by norm_num)
  have v : Covers (whole 2) 2 := by simpa using point 2
  exact ((harmonic_ok p s k).mul (slope_ok h a b)).mul (((v.mul f).mul
    (mass_ok h a b)).div (one.add e) (by linarith only [tailpos n k 1]))

omit q l u in
theorem opposite_ok : Covers (oBox c k) (oddLast n x k) :=
  (alt_ok _).mul (last_ok h a b p s)

end Fault.Enclose

/- Add the retained intervals and a rigorous tail. Only integer inequalities remain. -/
namespace Fault.Enclose

open Square Square.Beam

def accumulate (f : ℕ → Span) : ℕ → Span
  | 0 => whole 0
  | k + 1 => accumulate f k + f (1 + k)

def allTerms (f : ℕ → Span) := accumulate f 32 + band (-1) 1 10000
def before (a b : Span) := a.hi < b.lo
instance (a b : Span) : Decidable (before a b) := by unfold before; infer_instance

def Middle (c : Span) : Prop :=
  let v := allTerms (vMid c)
  before (allTerms (pMid c)) (whole 21 * v) ∧
    before (whole 128 * allTerms (lBox c) + whole 140 * v) (whole 1000 * allTerms (oBox c))
def Left (c y : Span) : Prop :=
  let v := allTerms (vBox c y)
  let z := whole 1000 * allTerms (kBox c y)
  before (whole 129 * v) z ∧ before (whole 128 * allTerms (hBox c y) + v) z
def Inner (c y : Span) : Prop :=
  before (allTerms (vBox c y)) (allTerms (hBox c y))
def Outer (c y : Span) : Prop :=
  let v := allTerms (vBox c y)
  before (whole 1000 * allTerms (hBox c y)) (whole 985 * v) ∧
    before (whole 351 * v) (whole 1000 * allTerms (kBox c y))

instance (c) : Decidable (Middle c) := by unfold Middle; dsimp only; infer_instance
instance (c y) : Decidable (Left c y) := by unfold Left; dsimp only; infer_instance
instance (c y) : Decidable (Inner c y) := by unfold Inner; infer_instance
instance (c y) : Decidable (Outer c y) := by unfold Outer; dsimp only; infer_instance

theorem partial_sum {F : ℕ → Span} {f : ℕ → ℝ} (r : ∀ k, 1 ≤ k → k ≤ 32 → Covers (F k) (f k))
    {n : ℕ} (a : n ≤ 32) : Covers (accumulate F n) (series f 1 n) := by
  induction n with
  | zero => simpa [accumulate, series] using zero
  | succ n ih =>
    rw [accumulate, series, Finset.sum_range_succ]
    exact (ih (by omega)).add (r (1 + n) (by omega) (by omega))

theorem complete {F : ℕ → Span} {f : ℕ → ℝ} {n : ℕ} (h : 150 ≤ n)
    (r : ∀ k, 1 ≤ k → k ≤ 32 → Covers (F k) (f k))
    (e : ∀ k, 1 ≤ k → k < n → |f k| ≤ cost k) : Covers (allTerms F) (total n f) := by
  have a := abs_le.mp (truncate (by omega : 51 ≤ n) e)
  have c : Covers (band (-1) 1 10000) (total n f - series f 1 32) :=
    cover_band (by decide) (by norm_num; linarith only [a.1]) (by simpa using a.2)
  simpa only [add_sub_cancel] using (partial_sum r le_rfl).add c

theorem cmp {a b : Span} {x y : ℝ} (c : before a b) (u : Covers a x) (v : Covers b y) :
    x < y := u.2.trans_lt ((div_lt_div_of_pos_right (Int.cast_lt.mpr c) den_pos).trans_le v.1)

end Fault.Enclose

/- From the integer comparisons to strict inequalities for the full real sums. -/
namespace Fault.Enclose

open Real Square.Beam

variable {n : ℕ} {c y : Span} {x t : ℝ} (h : 150 ≤ n)
  (p : 0 < sin x) (s : Covers c (2 * cos x))
  (q : Covers y t) (l : 1 / 3 ≤ t) (u : t ≤ 2 / 3)
include h p s

theorem Middle.sound (r : Middle c) :
    total n (P n x (1 / 2)) < 21 * total n (V n x (1 / 2)) ∧
    128 * total n (last n x) + 140 * total n (V n x (1 / 2)) < 1000 * total n (oddLast n x) := by
  have z : 51 ≤ n := by omega
  have v := complete h (fun _ a b => vm_ok h a b p s)
    (fun _ a b => tailV z a b p (by norm_num) (by norm_num))
  have e := complete h (fun _ a b => pm_ok h a b p s) (fun _ a b => tailP z a b p)
  have d := complete h (fun _ a b => last_ok h a b p s) (fun _ a b => tailL z a b p)
  have w := complete h (fun _ a b => opposite_ok h a b p s) (fun _ a b => tailO z a b p)
  constructor
  · simpa only [Int.cast_ofNat] using cmp r.1 e ((point 21).mul v)
  simpa only [Int.cast_ofNat] using cmp r.2 (((point 128).mul d).add
    ((point 140).mul v)) ((point 1000).mul w)

include q l u

theorem sums :
    Covers (allTerms (hBox c y)) (total n (H n x t)) ∧
    Covers (allTerms (kBox c y)) (total n (K n x t)) ∧
    Covers (allTerms (vBox c y)) (total n (V n x t)) :=
  ⟨complete h (fun _ a b => h_ok h a b p s q l u)
      (fun _ a b => tailH (by omega) a b p l u),
   complete h (fun _ a b => k_ok h a b p s q l u)
      (fun _ a b => tailK (by omega) a b p l u),
   complete h (fun _ a b => v_ok h a b p s q l u)
      (fun _ a b => tailV (by omega) a b p l u)⟩

theorem Left.sound (r : Left c y) :
    129 * total n (V n x t) < 1000 * total n (K n x t) ∧
    128 * total n (H n x t) + total n (V n x t) < 1000 * total n (K n x t) := by
  obtain ⟨z, k, v⟩ := sums h p s q l u
  constructor
  · simpa only [Int.cast_ofNat] using cmp r.1 ((point 129).mul v) ((point 1000).mul k)
  simpa only [Int.cast_ofNat] using cmp r.2 (((point 128).mul z).add v) ((point 1000).mul k)

theorem Inner.sound (r : Inner c y) : total n (V n x t) < total n (H n x t) := by
  obtain ⟨z, _, v⟩ := sums h p s q l u
  exact cmp r v z

theorem Outer.sound (r : Outer c y) :
    1000 * total n (H n x t) < 985 * total n (V n x t) ∧
    351 * total n (V n x t) < 1000 * total n (K n x t) := by
  obtain ⟨z, k, v⟩ := sums h p s q l u
  constructor
  · simpa only [Int.cast_ofNat] using cmp r.1 ((point 1000).mul z) ((point 985).mul v)
  simpa only [Int.cast_ofNat] using cmp r.2 ((point 351).mul v) ((point 1000).mul k)

end Fault.Enclose

/- Center of every odd grid of order at least 151. -/
namespace Fault.Enclose

set_option maxRecDepth 100000
set_option maxHeartbeats 12000000

def scale (l u : ℤ) := band l u 100000
def axisBox := scale 199956 200000
def innerBox := scale 100000 104200

theorem mid : Middle axisBox := by decide +kernel

end Fault.Enclose
