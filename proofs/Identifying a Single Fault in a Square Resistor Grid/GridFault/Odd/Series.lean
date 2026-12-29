import GridFault.Geometry.Edge
import GridFault.Ratios

/-!
# Series bounds for the reflecting square
-/

noncomputable section

/- Rational estimates on the higher modes. No asymptotics are used. -/
namespace Fault.Square
open Finset

def base (k : ℕ) : ℝ := if k ≤ 10 then 89 / 20 else 11 / 5
def wide (k : ℕ) : ℝ := if k ≤ 10 then 1 + (k : ℝ)^2 / 250 else 5
def early (k : ℕ) : ℝ := 101 / 50 * (k : ℝ)^3 * wide k / (base k ^ k)^2
def late (k : ℕ) : ℝ := 53 / 50 * (k : ℝ)^3 / base k ^ k

theorem base_pos (k) : 0 < base k := by unfold base; split <;> norm_num

theorem wide_min (k) : 1 ≤ wide k := by
  unfold wide
  split
  · exact le_add_of_nonneg_right (by positivity)
  · norm_num

theorem early_pos {k} (h : 0 < k) : 0 < early k := by
  have := base_pos k
  have a : 0 < wide k := zero_lt_one.trans_le (wide_min k)
  unfold early
  positivity

theorem late_pos {k} (h : 0 < k) : 0 < late k := by
  have := base_pos k
  unfold late
  positivity

private theorem power_step (k : ℕ) (h : 11 ≤ k) :
    ((k : ℝ) + 1)^3 ≤ (33 / 25) * (k : ℝ)^3 := by
  have hk : (11 : ℝ) ≤ k := by exact_mod_cast h
  have a := pow_le_pow_left₀ (show (0 : ℝ) ≤ k + 1 by positivity)
    (show (k : ℝ) + 1 ≤ 12 / 11 * k by linarith) 3
  linarith only [a, show 0 ≤ (k : ℝ)^3 by positivity]

theorem early_step (k : ℕ) (h : 11 ≤ k) : early (k + 1) ≤ 3 / 5 * early k := by
  have a := power_step k h
  simp only [early, base, wide, if_neg (by omega : ¬ k + 1 ≤ 10),
    if_neg (by omega : ¬ k ≤ 10), pow_succ _ k, Nat.cast_add, Nat.cast_one]
  rw [mul_pow, div_mul_eq_div_div, ← mul_div_assoc, div_right_comm]
  apply div_le_div_of_nonneg_right _ (by positivity)
  norm_num
  linarith only [a, show 0 ≤ (k : ℝ)^3 by positivity]

theorem late_step (k : ℕ) (h : 11 ≤ k) : late (k + 1) ≤ 3 / 5 * late k := by
  have a := power_step k h
  simp only [late, base, if_neg (by omega : ¬ k + 1 ≤ 10),
    if_neg (by omega : ¬ k ≤ 10), pow_succ _ k, Nat.cast_add, Nat.cast_one]
  rw [div_mul_eq_div_div, ← mul_div_assoc, div_right_comm]
  apply div_le_div_of_nonneg_right _ (by positivity)
  linarith only [a]

def series (f : ℕ → ℝ) (lo len : ℕ) : ℝ :=
  ∑ i ∈ range len, f (lo + i)

theorem peel (f : ℕ → ℝ) (lo len : ℕ) :
    series f lo (len + 1) = f lo + series f (lo + 1) len := by
  simp only [series, sum_range_succ', Nat.add_zero]
  rw [add_comm]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by rw [← add_assoc, add_right_comm]

private theorem numeric (f : ℕ → ℝ) (pos : ∀ k, 0 < k → 0 < f k)
    (step : ∀ k, 11 ≤ k → f (k + 1) ≤ 3 / 5 * f k)
    (a b len : ℕ) (h : a + b = 11) (c : b ≤ len) :
    series f a len ≤ series f a b + 5 / 2 * f 11 := by
  have d (n) : series f 11 n ≤ 5 / 2 * f 11 - 5 / 2 * f (11 + n) := by
    induction n with
    | zero => simp [series]
    | succ n ih =>
      rw [series, sum_range_succ]
      rw [series] at ih
      have q := step (11 + n) (by omega)
      rw [Nat.add_succ]
      linarith
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le c
  simp only [series, sum_range_add, ← Nat.add_assoc, h]
  exact add_le_add_left ((d n).trans (sub_le_self _ (mul_nonneg (by norm_num)
    (pos _ (by omega)).le))) _

set_option maxHeartbeats 1200000

theorem early_cost (len : ℕ) (h : 9 ≤ len) : series early 2 len < 27 / 500 := by
  apply lt_of_le_of_lt (numeric _ (fun _ => early_pos) early_step 2 9 len rfl h)
  norm_num [series, sum_range_succ, early, wide, base]

theorem high_cost (len : ℕ) (h : 8 ≤ len) : series early 3 len < 1 / 100 := by
  apply lt_of_le_of_lt (numeric _ (fun _ => early_pos) early_step 3 8 len rfl h)
  norm_num [series, sum_range_succ, early, wide, base]

theorem late_cost (len : ℕ) (h : 10 ≤ len) : series late 1 len < 2 := by
  apply lt_of_le_of_lt (numeric _ (fun _ => late_pos) late_step 1 10 len rfl h)
  norm_num [series, sum_range_succ, late, base]

end Fault.Square

/- Concavity and bounds for the first mode control the full comparison. -/
namespace Fault.Square
open Finset

theorem chord {b : ℕ} {f : ℕ → ℝ} (lo : 0 < f 1) (hi : 0 < f b)
    (step : ∀ j, 1 < j → j < b → f (j - 1) + f (j + 1) < 2 * f j)
    (i) (h : 1 ≤ i) (q : i ≤ b) : 0 < f i := by
  let t : Grid.Row b := ⟨i, by omega⟩
  obtain ⟨j, hj, le, _⟩ := Grid.first_minimum (fun x : Grid.Row b => 1 ≤ x.val)
    (fun x => f x.val) (fun x => x.val) t h
  apply lt_of_lt_of_le _ (le t h)
  change 1 ≤ j.val at hj
  change 0 < f j.val
  rcases hj.eq_or_lt with e | l
  · rwa [← e]
  rcases (show j.val ≤ b by omega).eq_or_lt with e | r
  · rwa [e]
  have a : f j.val ≤ f (j.val - 1) := le ⟨_, by omega⟩ (by dsimp; omega)
  have c : f j.val ≤ f (j.val + 1) := le ⟨_, by omega⟩ (by dsimp; omega)
  linarith only [step j.val l r, a, c]

abbrev Wave := ℕ → ℕ → ℝ

structure Bounds (n b : ℕ) (w : ℝ) (s : ℕ → ℝ) (P Q : Wave) : Prop where
  size : 51 ≤ n
  end_pos : 1 ≤ b
  weight : 2 / 25 ≤ w
  sine_one : s 1 = 1
  sine_high : 16 ≤ s b
  sine_pos : ∀ j, 1 ≤ j → j ≤ b → 0 < s j
  sine_bend : ∀ j, 1 < j → j < b → s (j - 1) + s (j + 1) < 2 * s j
  first : ∀ j, 1 ≤ j → j ≤ b → P j 1 = 2 * w * s j
  second : ∀ j, 1 ≤ j → j ≤ b → P j 2 = 0
  cost : ∀ j k, 1 ≤ j → j ≤ b → 3 ≤ k → k < n →
    -(2 * s j) * early k ≤ P j k
  ground : Q 1 1 ≤ 251 / 250 * w
  near_end : ∀ k, 2 ≤ k → k < n → Q 1 k ≤ early k
  far_end : ∀ k, 1 ≤ k → k < n → Q b k ≤ late k
  bend : ∀ j k, 1 < j → j < b → 1 ≤ k → k < n →
    2 * Q j k ≤ Q (j - 1) k + Q (j + 1) k

theorem series_le {a b : ℕ} {f g : ℕ → ℝ}
    (h : ∀ k, a ≤ k → k < a + b → f k ≤ g k) :
    series f a b ≤ series g a b :=
  sum_le_sum fun i hi => h _ (by omega) (by have := mem_range.mp hi; omega)

theorem series_mul (z : ℝ) (a b : ℕ) (f : ℕ → ℝ) :
    series (fun i => z * f i) a b = z * series f a b := by rw [series, series, mul_sum]

theorem series_add (a b : ℕ) (f g : ℕ → ℝ) :
    series (fun i => f i + g i) a b = series f a b + series g a b := by
  rw [series, series, series, sum_add_distrib]

variable {n b : ℕ} {w : ℝ} {s : ℕ → ℝ} {P Q : Wave}

theorem Bounds.below (h : Bounds n b w s P Q) (j) (a : 1 ≤ j) (d : j ≤ b) :
    2 * (w - 1 / 100) * s j ≤ series (P j) 1 (n - 1) := by
  have hn := h.size
  have la : 0 < s j := h.sine_pos j a d
  have q : -(2 * s j) * series early 3 (n - 3) ≤ series (P j) 3 (n - 3) := by
    rw [← series_mul]
    exact series_le fun k lk uk => h.cost j k a d lk (by omega)
  have c := mul_lt_mul_of_neg_left (high_cost (n - 3) (by omega)) (neg_neg_of_pos
    (show 0 < 2 * s j by positivity))
  rw [show n - 1 = n - 3 + 1 + 1 by omega, peel, peel, h.first j a d, h.second j a d]
  change _ ≤ 2 * w * s j + (0 + series (P j) 3 (n - 3))
  linarith only [q, c]

theorem Bounds.above (h : Bounds n b w s P Q) (i) (hi : 1 ≤ i) (bi : i ≤ b) :
    series (Q i) 1 (n - 1) < 2 * (w - 1 / 100) * s i := by
  have hn := h.size
  have hw := h.weight
  have pos : 0 < 2 * (w - 1 / 100) := by linarith
  suffices e : 0 < 2 * (w - 1 / 100) * s i - series (Q i) 1 (n - 1) from sub_pos.mp e
  apply chord (f := fun j => 2 * (w - 1 / 100) * s j - series (Q j) 1 (n - 1)) _ _ _ i hi bi
  · have c : series (Q 1) 2 (n - 2) ≤ series early 2 (n - 2) :=
      series_le fun k lk uk => h.near_end k lk (by omega)
    dsimp only
    rw [show n - 1 = n - 2 + 1 by omega, peel, h.sine_one]
    linarith only [hw, h.ground, c, early_cost (n - 2) (by omega)]
  · have c : series (Q b) 1 (n - 1) ≤ series late 1 (n - 1) :=
      series_le fun k lk uk => h.far_end k lk (by omega)
    linarith only [hw, mul_le_mul_of_nonneg_left h.sine_high pos.le, c, late_cost (n - 1) (by omega)]
  · intro j a d
    have z : 2 * series (Q j) 1 (n - 1) ≤
        series (Q (j - 1)) 1 (n - 1) + series (Q (j + 1)) 1 (n - 1) := by
      rw [← series_mul, ← series_add]
      exact series_le fun k lk uk => h.bend j k a d lk (by omega)
    linarith only [z, mul_lt_mul_of_pos_left (h.sine_bend j a d) pos]

theorem Bounds.compare (h : Bounds n b w s P Q) (i) (hi : 1 ≤ i) (bi : i ≤ b) :
    series (Q i) 1 (n - 1) < series (P i) 1 (n - 1) :=
  (h.above i hi bi).trans_le (h.below i hi bi)

end Fault.Square

/- A vertex of degree at most four gives a lower bound on the self resistance. -/
namespace Fault.Grid
open Region

variable {m : ℕ} {e f : Edge m} {s u : Site m} {c d t : ℝ}

theorem pin_energy (v : Node m) : energy (link m) one (basisAt v) (basisAt v) ≤ 4 := by
  rw [parts]
  have e : (∑ w, lap (basisAt v) w * basisAt v w) = lap (basisAt v) v := by
    simp [basisAt]
  rw [e]
  have p (w : Node m) : 0 ≤ basisAt v w := by unfold basisAt; split <;> norm_num
  rw [lap, show basisAt v v = 1 by simp [basisAt]]
  linarith only [p (prev v.1, v.2), p (next v.1, v.2), p (v.1, prev v.2), p (v.1, next v.2)]

theorem link_ne (e : Edge m) : (link m e).2 ≠ (link m e).1 := by
  rcases e with ⟨i, j⟩|⟨i, j⟩ <;> simp [link, Fin.ext_iff]

theorem self_quarter (e : Edge m) : 1 / 4 ≤ selfR e := by
  let p := link m e
  let z := unit p
  let a := basisAt p.1
  let E := energy (link m) one
  have l : 0 ≤ E ((4 : ℝ) • z - a) ((4 : ℝ) • z - a) := by
    rw [show E = energy (link m) one from rfl, healthy_energy]
    exact Finset.sum_nonneg fun i _ => sq_nonneg _
  have r : E z = drop p := unit_spec p
  have v : E a z = drop p a := by rw [show E = energy (link m) one from rfl, energy_symm]; exact congrArg (· a) r
  have k : drop p a = 1 := by simp [drop_apply, a, p, basisAt, link_ne]
  have u : E a a ≤ 4 := pin_energy _
  simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply,
    smul_eq_mul, r, v, k] at l
  change 1 / 4 ≤ drop p z
  linarith only [l, u]

/- A single square supplies a three-edge bypass. Its energy gives the other resistance bound. -/

private theorem four_terms {α : Type} [Fintype α] [DecidableEq α] (x y u v : α)
    (a : x ≠ y) (b : x ≠ u) (d : x ≠ v) (f : y ≠ u) (g : y ≠ v) (h : u ≠ v)
    (w : α → ℝ) :
    w x^2 + w y^2 + w u^2 + w v^2 ≤ ∑ i, w i^2 := by
  have z : ∑ i ∈ ({x, y, u, v}: Finset α), w i^2 ≤ ∑ i, w i^2 :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => sq_nonneg _)
  simpa [a, b, d, f, g, h, add_assoc] using z

theorem bypass (i j : Row m) :
    selfR (m := m) (.inr (i, j.succ)) ≤ 3 / 4 := by
  let e : Edge m := .inr (i, j.succ)
  let w (a : Edge m) := drop (link m a) (unit (link m e))
  let u : Edge m := .inl (j, i.castSucc)
  let v : Edge m := .inl (j, i.succ)
  let t : Edge m := .inr (i, j.castSucc)
  have r : (∑ a, w a^2) = w e := by
    unfold w
    rw [← healthy_energy, show energy (link m) one (unit (link m e)) = drop (link m e) from
      unit_spec _]
  have h := four_terms e u v t (by simp [e, u]) (by simp [e, v])
    (by simp [e, t, Fin.ext_iff]) (by simp [u, v, Fin.ext_iff]) (by simp [u, t]) (by simp [v, t]) w
  rw [r] at h
  have d : w e = -w u + w v + w t := by simp only [w, e, t, u, v, link, drop_apply]; ring
  change w e ≤ 3 / 4
  by_contra! f
  nlinarith only [h, f, sq_nonneg (w t - w v), sq_nonneg (w u + w t), sq_nonneg (w u + w v),
    congrArg (·^2) d]

theorem east_bypass (u : Site m) : selfR (locate east u) ≤ 3 / 4 := by
  have a := Fin.lt_def.mp u.upper
  rw [locate]
  generalize q : u.j.rev = j at *
  induction j using Fin.cases with
  | zero => simp at a
  | succ j => exact bypass _ _

end Fault.Grid

/- Fixed-point interval arithmetic. The endpoints are integers with a shared positive denominator. -/
namespace Fault.Enclose

def den : ℤ := 100000000000000000000000000
structure Span where
  lo : ℤ
  hi : ℤ
  deriving Repr

noncomputable def read (t : ℤ) := (t : ℝ) / (den : ℝ)

def Covers (a : Span) (x : ℝ) := read a.lo ≤ x ∧ x ≤ read a.hi

def ceilQ (a b : ℤ) := -((-a) / b)
def whole (t : ℤ) : Span := ⟨t * den, t * den⟩
def band (l h d : ℤ) : Span := ⟨l * den / d, ceilQ (h * den) d⟩

instance : Add Span := ⟨fun u v => ⟨u.lo + v.lo, u.hi + v.hi⟩⟩
instance : Neg Span := ⟨fun u => ⟨-u.hi, -u.lo⟩⟩
instance : Sub Span := ⟨fun u v => u + (-v)⟩

theorem den_pos : (0 : ℝ) < den := Int.cast_pos.mpr (by decide)

theorem floor_le (t : ℤ) {d : ℤ} (h : 0 < d) : ((t / d : ℤ) : ℝ) ≤ (t : ℝ) / d := by
  rw [le_div_iff₀ (Int.cast_pos.mpr h), ← Int.cast_mul, Int.cast_le]
  exact Int.ediv_mul_le _ h.ne'

theorem ceil_ge (t : ℤ) {d : ℤ} (h : 0 < d) : (t : ℝ) / d ≤ (ceilQ t d : ℝ) := by
  have a := floor_le (-t) h
  rw [Int.cast_neg, neg_div] at a
  rw [ceilQ, Int.cast_neg]
  linarith only [a]

theorem mono {s t : ℤ} (h : s ≤ t) : read s ≤ read t :=
  div_le_div_of_nonneg_right (Int.cast_le.mpr h) den_pos.le

theorem point (t : ℤ) : Covers (whole t) t := by
  simp only [Covers, whole, read, Int.cast_mul, mul_div_cancel_right₀ _ den_pos.ne', le_refl, and_self]

theorem zero : Covers (whole 0) 0 := by simpa using point 0

theorem one : Covers (whole 1) 1 := by simpa using point 1

theorem cover_band {x : ℝ} {l h d : ℤ} (p : 0 < d)
    (a : (l : ℝ) / d ≤ x) (b : x ≤ (h : ℝ) / d) : Covers (band l h d) x := by
  constructor
  · refine le_trans ?_ a
    have e := div_le_div_of_nonneg_right (floor_le (l * den) p) den_pos.le
    rw [Int.cast_mul, div_right_comm _ _ (den : ℝ), mul_div_cancel_right₀ _ den_pos.ne'] at e
    exact e
  refine b.trans ?_
  have e := div_le_div_of_nonneg_right (ceil_ge (h * den) p) den_pos.le
  rw [Int.cast_mul, div_right_comm _ _ (den : ℝ), mul_div_cancel_right₀ _ den_pos.ne'] at e
  exact e

variable {a b : Span} {x y : ℝ}

theorem Covers.add (u : Covers a x) (v : Covers b y) : Covers (a + b) (x + y) := by
  change read (a.lo + b.lo) ≤ _ ∧ _ ≤ read (a.hi + b.hi)
  simp only [read, Int.cast_add, add_div]
  exact ⟨add_le_add u.1 v.1, add_le_add u.2 v.2⟩

theorem Covers.neg (u : Covers a x) : Covers (-a) (-x) := by
  change read (-a.hi) ≤ _ ∧ _ ≤ read (-a.lo)
  simp only [read, Int.cast_neg, neg_div]
  exact ⟨neg_le_neg u.2, neg_le_neg u.1⟩

theorem Covers.sub (u : Covers a x) (v : Covers b y) : Covers (a - b) (x - y) := by
  rw [sub_eq_add_neg x]
  exact u.add v.neg

end Fault.Enclose

/- Enclose all four products, then use convexity. Reciprocals are used only above one half. -/
namespace Fault.Enclose

def hull (a b : Span) : Span := ⟨min a.lo b.lo, max a.hi b.hi⟩
def times (s t : ℤ) : Span := ⟨(s * t) / den, ceilQ (s * t) den⟩
def byScalar (s : ℤ) (a : Span) := hull (times s a.lo) (times s a.hi)
instance : Mul Span := ⟨fun a b => hull (byScalar a.lo b) (byScalar a.hi b)⟩

def reciprocal (a : Span) : Span := ⟨den^2 / a.hi, ceilQ (den^2) (max a.lo (den / 2))⟩
def quotient (a b : Span) := a * reciprocal b

variable {a b : Span} {x y : ℝ}

theorem Covers.left (h : Covers a x) (b : Span) : Covers (hull a b) x :=
  ⟨(mono (min_le_left ..)).trans h.1, h.2.trans (mono (le_max_left ..))⟩

theorem Covers.right (h : Covers b x) (a : Span) : Covers (hull a b) x :=
  ⟨(mono (min_le_right ..)).trans h.1, h.2.trans (mono (le_max_right ..))⟩

theorem product (s t : ℤ) : Covers (times s t) (read s * read t) := by
  have f := div_le_div_of_nonneg_right (floor_le (s * t) (show 0 < den by decide)) den_pos.le
  have g := div_le_div_of_nonneg_right (ceil_ge (s * t) (show 0 < den by decide)) den_pos.le
  have p : (↑(s * t) : ℝ) / den / den = read s * read t := by rw [Int.cast_mul, read, read]; ring
  rw [p] at f g
  exact ⟨f, g⟩

theorem endpoints (h : Covers a x)
    (l : Covers b (read a.lo * y)) (u : Covers b (read a.hi * y)) : Covers b (x * y) := by
  rcases le_total 0 y with v|v
  · exact ⟨l.1.trans (mul_le_mul_of_nonneg_right h.1 v),
      (mul_le_mul_of_nonneg_right h.2 v).trans u.2⟩
  exact ⟨u.1.trans (mul_le_mul_of_nonpos_right h.2 v),
    (mul_le_mul_of_nonpos_right h.1 v).trans l.2⟩

theorem scalar (s : ℤ) (h : Covers a x) : Covers (byScalar s a) (read s * x) := by
  rw [mul_comm]
  apply endpoints h
  · rw [mul_comm]; exact (product s a.lo).left _
  rw [mul_comm]; exact (product s a.hi).right _

theorem Covers.mul (h : Covers a x) (g : Covers b y) : Covers (a * b) (x * y) :=
  endpoints h ((scalar _ g).left _) ((scalar _ g).right _)

theorem Covers.inv (h : Covers a x) (v : 1 / 2 ≤ x) : Covers (reciprocal a) x⁻¹ := by
  have p : 0 < x := by linarith
  have hi : 0 < a.hi := by
    have t := p.trans_le h.2
    have r := (lt_div_iff₀ den_pos).mp t
    rw [zero_mul] at r
    exact Int.cast_pos.mp r
  have lo : 0 < max a.lo (den / 2) := lt_of_lt_of_le (by decide : 0 < den / 2) (le_max_right ..)
  have eq (k : ℤ) : ((↑(den^2 : ℤ) : ℝ) / k) / den = (read k)⁻¹ := by
    rw [Int.cast_pow, read, inv_div, div_right_comm, pow_two, mul_div_cancel_right₀ _ den_pos.ne']
  have u := div_le_div_of_nonneg_right (floor_le (den^2) hi) den_pos.le
  have w := div_le_div_of_nonneg_right (ceil_ge (den^2) lo) den_pos.le
  rw [eq] at u w
  have b : read (max a.lo (den / 2)) ≤ x := by
    rcases le_total a.lo (den / 2) with z|z
    · rw [max_eq_right z]
      exact le_trans (by norm_num [read, den] : read (den / 2) ≤ 1 / 2) v
    rw [max_eq_left z]; exact h.1
  have n : 0 < read (max a.lo (den / 2)) := div_pos (Int.cast_pos.mpr lo) den_pos
  exact ⟨u.trans (by simpa only [one_div] using one_div_le_one_div_of_le p h.2),
    (show x⁻¹ ≤ (read (max a.lo (den / 2)))⁻¹ by simpa only [one_div] using one_div_le_one_div_of_le n b).trans w⟩

theorem Covers.div (h : Covers a x) (g : Covers b y) (v : 1 / 2 ≤ y) :
    Covers (quotient a b) (x / y) := by rw [div_eq_mul_inv]; exact h.mul (g.inv v)

end Fault.Enclose

/- Translate a comparison of ordinary mode sums back to the Dirichlet square. -/
namespace Fault.Square
open Finset

open Grid
variable {m : ℕ} {s x y : Field m m} {a : Row m → ℝ}

theorem series_fin (f : ℕ → ℝ) (m : ℕ) :
    series f 1 (m + 1) = ∑ k : Row m, f (k.val + 1) := by
  rw [series, ← Fin.sum_univ_eq_sum_range]
  exact sum_congr rfl fun k _ => by rw [Nat.add_comm]

theorem Modes.gap (h : Modes x y a) (hs : Kernel true s)
    {P Q : Wave} {u : ℕ → ℝ} {b : ℕ} {w d : ℝ} (hm : m = 2 * b + 1)
    (hp : 0 < d) (bound : Bounds (m + 2) b w u P Q)
    (left : ∀ j : Row m, j.succ < j.succ.rev → ∀ k : Row m,
      d * P (j.val + 1) (k.val + 1) = (x j k + x j.rev k) * y (Fin.last m) k)
    (right : ∀ j : Row m, j.succ < j.succ.rev → ∀ k : Row m,
      d * Q (j.val + 1) (k.val + 1) = x 0 k * (y (prev j.rev) k - y j.rev k)) :
    BoundaryGap s := by
  intro j hj
  have top : j.val + 1 ≤ b := by
    have r := Fin.lt_def.mp hj
    rw [Fin.val_rev, Fin.val_succ] at r
    omega
  have e := mul_lt_mul_of_pos_left (bound.compare (j.val + 1) (by omega) top) hp
  rw [show m + 2 - 1 = m + 1 by omega, series_fin, series_fin, mul_sum, mul_sum] at e
  simp_rw [left j hj, right j hj, add_mul, mul_sub] at e
  rw [sum_sub_distrib, sum_add_distrib, h.expansion hs, h.expansion hs,
    h.expansion hs, h.expansion hs, ← mul_sub, ← mul_add,
    kernel_symm hs j (Fin.last m), kernel_symm hs j.rev (Fin.last m)] at e
  exact lt_of_mul_lt_mul_left e h.weight_pos.le

/-- A convenient index for a natural number string with zero endpoints. -/
def pos (i : Row m) : ℕ := i.val + 1

theorem pos_le (i : Row m) : pos i < m + 2 := by unfold pos; omega

theorem pos_pos (i : Row m) : 1 ≤ pos i := by unfold pos; omega
@[simp] theorem pos_first : pos (0 : Row m) = 1 := rfl
@[simp] theorem pos_end : pos (Fin.last m) = m + 1 := rfl

theorem pos_reverse (i : Row m) : pos i.rev = m + 2 - pos i := by
  unfold pos
  rw [Fin.val_rev]
  omega

theorem pos_before {i : Row m} (nz : i ≠ 0) : pos (prev i) = pos i - 1 := by
  induction i using Fin.cases with
  | zero => contradiction
  | succ i => simp [pos]

theorem pos_after {i : Row m} (nz : i ≠ Fin.last m) : pos (next i) = pos i + 1 := by
  induction i using Fin.lastCases with
  | last => contradiction
  | cast i => simp [pos]

theorem line_pos (f : ℕ → ℝ) (i : Row m) :
    line true (fun j => f (pos j)) i =
      2 * f (pos i) - f (pos i - 1) - f (pos i + 1) +
        (if 0 = i then f 0 else 0) + (if i = Fin.last m then f (m + 2) else 0) := by
  have a : f (pos (prev i)) = f (pos i - 1) +
      (if i = 0 then f (pos i) else 0) - (if 0 = i then f 0 else 0) := by
    by_cases h : i = 0
    · subst i
      simp
    · simp [h, Ne.symm h, pos_before h]
  have b : f (pos (next i)) = f (pos i + 1) +
      (if i = Fin.last m then f (pos i) else 0) -
      (if i = Fin.last m then f (m + 2) else 0) := by
    by_cases h : i = Fin.last m
    · subst i
      simp
    · simp [h, pos_after h]
  simp only [line, true_and, a, b]
  ring

end Fault.Square

/- Convert elementary exponential and trigonometric bounds into each mode's contribution. -/
namespace Fault.Square
open Finset

variable {k : ℕ} {x z p q r v : ℝ}

theorem base_pow (h : 1 ≤ k) : 89 / 20 ≤ base k ^ k := by
  unfold base
  split
  · simpa using pow_le_pow_right₀ (show (1 : ℝ) ≤ 89 / 20 by norm_num) h
  · exact le_trans (by norm_num : (89 : ℝ) / 20 ≤ (11 / 5)^2)
      (pow_le_pow_right₀ (by norm_num) (by omega))

theorem den_first (h : 1 ≤ k) (e : base k ^ k ≤ x) :
    (base k ^ k)^2 ≤ 101 / 50 * ((x^2 - (x^2)⁻¹) / 2) := by
  have z := (base_pow h).trans e
  have xp : 0 < x := by linarith
  have xl : 19 ≤ x^2 := by nlinarith
  have sm : (x^2)⁻¹ ≤ 1 / 19 := by rw [← one_div]; exact one_div_le_one_div_of_le (by norm_num) xl
  exact (pow_le_pow_left₀ (by exact pow_nonneg (base_pos k).le _) e 2).trans (by linarith)

theorem den_last (h : 1 ≤ k) (e : base k ^ k ≤ x) :
    base k ^ k ≤ 53 / 50 * (x - x⁻¹) := by
  have z := (base_pow h).trans e
  have sm : x⁻¹ ≤ 1 / (89 / 20) := by rw [← one_div]; exact one_div_le_one_div_of_le (by norm_num) z
  exact e.trans (by linarith)

theorem cost_top (hq : 0 ≤ q) (pp : p ≤ (k : ℝ)^2) (qq : q ≤ k)
    (hz : 0 < z) (bound : (base k ^ k)^2 ≤ 101 / 50 * z) :
    p * q / z * wide k ≤ early k := by
  have hk := base_pos k
  have hw := zero_lt_one.trans_le (wide_min k)
  have a : p * q ≤ (k : ℝ)^3 := by
    rw [show (k : ℝ)^3 = (k : ℝ)^2 * k by ring]
    exact mul_le_mul pp qq hq (sq_nonneg _)
  rw [early, div_mul_eq_mul_div, div_le_div_iff₀ hz (by positivity)]
  calc
    _ ≤ ((k : ℝ)^3 * wide k) * (101 / 50 * z) :=
      mul_le_mul (mul_le_mul_of_nonneg_right a hw.le) bound (sq_nonneg _) (by positivity)
    _ = _ := by ring

theorem cost_high (sp : 0 < r) (hp : 0 ≤ p) (pp : p ≤ (k : ℝ)^2)
    (lo : -(k : ℝ) * r ≤ v) (hz : 0 < z) (bound : (base k ^ k)^2 ≤ 101 / 50 * z) :
    -(2 * r) * early k ≤ 2 * p * v / z := by
  have a : 0 ≤ p * (k : ℝ) / z := by positivity
  have b := cost_top (Nat.cast_nonneg k) pp le_rfl hz bound
  have q := (le_mul_of_one_le_right a (wide_min k)).trans b
  calc
    _ ≤ -(2 * r) * (p * (k : ℝ) / z) :=
      mul_le_mul_of_nonpos_left q (by simp [sp.le])
    _ = 2 * p * (-(k : ℝ) * r) / z := by ring
    _ ≤ _ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left lo (by positivity)) hz.le

theorem cost_bottom (hq : 0 ≤ q) (pp : p ≤ (k : ℝ)^2) (qq : q ≤ k)
    (hz : 0 < z) (bound : base k ^ k ≤ 53 / 50 * z) :
    p * q / z ≤ late k := by
  have hk := base_pos k
  have a : p * q ≤ (k : ℝ)^3 := by
    rw [show (k : ℝ)^3 = (k : ℝ)^2 * k by ring]
    exact mul_le_mul pp qq hq (sq_nonneg _)
  rw [late, div_le_div_iff₀ hz (by positivity)]
  calc
    _ ≤ (k : ℝ)^3 * (53 / 50 * z) :=
      mul_le_mul a bound (by positivity) (by positivity)
    _ = _ := by ring

end Fault.Square
