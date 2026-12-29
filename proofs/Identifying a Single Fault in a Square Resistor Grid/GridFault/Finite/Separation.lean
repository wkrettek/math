import GridFault.Finite.Encoding
import GridFault.Geometry.Transport
import GridFault.Readings

/-!
# Interval enclosure, edge ranking and the strict-chain theorem
-/

noncomputable section

/- The evaluator uses only natural number arithmetic. Edge labels encode (row,cut,orientation). -/
namespace Fault.Grid.Pack

variable {m n k : ℕ}

def sample (m seed i j : ℕ) :=
  ((cols m seed i).2 >>> (width m * j + (3 * m + 6))) % (2^100)
def distance (x y : ℕ) := x - y + (y - x)
def estimate (m seed t label : ℕ) : ℕ × ℕ :=
  let i := label / 2 % (m + 1)
  let j := label / 2 / (m + 1) % (m + 2)
  let v := sample m seed
  let a := v i j
  let b := v (m - i) j
  let c := v i (m + 1 - j)
  let d := v (m - i) (m + 1 - j)
  let e := a + b
  let f := distance a c
  let vertical := label % 2 == 1
  let h := if m % 2 == 0 then (if vertical then c + d else distance b d)
    else if vertical then
      distance (v i (j - 1) + v i (min (m + 1) (j + 1)) + d) a
    else distance ((if i = 0 then 0 else v (i - 1) j) + (if i = m then 0 else v (i + 1) j) + d) a
  (if vertical then t * f + e else t * e + f, e + f + h)
def ahead (t : ℕ) (a b : ℕ × ℕ) :=
  let r := 32 * (t + 1)
  Nat.ble (r + 1) a.2 && Nat.ble (r + 1) b.2 &&
  Nat.ble ((a.1 + r) * (b.2 + r) + 1) ((b.1 - r) * (a.2 - r))
def checks (m seed t d count : ℕ) : Bool :=
  Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => true) (fun _ g z =>
    let rest := z >>> 16
    ahead t (estimate m seed t (z % 65536)) (estimate m seed t (rest % 65536)) && g rest)
    count d

/- A maximum principle and a final truncation give an absolute error of at most 2 units on a 96-bit scale. -/

noncomputable section
variable {s : ℕ} {g : Field m (m + 1)}

theorem exact_bound (h : accepts m s = true) (hg : Green g) (i j) :
    |delta s g i j| ≤ err m := by
  let u : Field m (m + 1) := fun _ _ => err m
  have hi (x : Row m) (y : Axis m) : |rect false (delta s g) x y| ≤ rect false u x y := by
    apply (bound h hg x y).trans
    simp only [rect, line, u, sub_self, true_and, Bool.false_eq_true, false_and,
      if_false, add_zero, zero_add]
    split_ifs <;> simp
  have l := rect_nonneg (f := fun x y => u x y + delta s g x y) (kill := false) (by
    intro x y
    rw [rect_add]
    linarith only [(abs_le.mp (hi x y)).1]) i j
  have r := rect_nonneg (f := fun x y => u x y - delta s g x y) (kill := false) (by
    intro x y
    rw [rect_sub]
    linarith only [(abs_le.mp (hi x y)).2]) i j
  dsimp [u] at l r
  rw [abs_le]
  constructor <;> linarith only [l, r]

theorem quotient (m s i j : ℕ) : sample m s i j = val m s i j / err m := by
  simp only [sample, val, dig, atRow, Nat.shiftRight_eq_div_pow, err]
  rw [show width m = 3 * m + 6 + 100 by unfold width; omega, pow_add (2 : ℕ) (3 * m + 6) 100,
    Nat.mod_mul_right_div_self, Nat.div_div_eq_div_mul, ← pow_add]

def scale : ℝ := 2^96

theorem scale_pos : 0 < scale := by unfold scale; positivity

theorem scale_eq (m : ℕ) : (mag m : ℝ) = (err m : ℝ) * scale := by
  simp only [mag, err, scale, Nat.cast_pow, Nat.cast_ofNat, ← pow_add]

theorem accuracy (h : accepts m s = true) (hg : Green g) (i : Row m) (j : Axis m) :
    |(sample m s i.val j.val : ℝ) - scale * g i j| ≤ 2 := by
  have e := abs_le.mp (exact_bound h hg i j)
  simp only [delta, table, scale_eq] at e
  have r : (0 : ℝ) < err m := by exact_mod_cast epos m
  have a : (sample m s i.val j.val : ℝ) * err m ≤ val m s i.val j.val := by
    rw [quotient]
    exact_mod_cast Nat.div_mul_le_self _ _
  have b : (val m s i.val j.val : ℝ) < ((sample m s i.val j.val : ℝ) + 1) * err m := by
    rw [quotient]
    exact_mod_cast Nat.lt_mul_div_succ _ (epos m) |>.trans_eq (Nat.mul_comm _ _)
  rw [abs_le]
  constructor <;> apply le_of_mul_le_mul_right _ r <;> linarith only [e.1, e.2, a, b, r]

end
end Fault.Grid.Pack

/- Transport absolute error through the unit-current formulas. -/
namespace Fault.Grid.Pack

variable {m n k : ℕ}

noncomputable section
variable {s a b : ℕ} {g : Field m (m + 1)} {x y r v : ℝ}

def Close (a : ℕ) (x r : ℝ) := |(a : ℝ) - scale * x| ≤ r

theorem Close.inc (h : Close a x r) (l : r ≤ v) : Close a x v := le_trans h l

theorem Close.add (h : Close a x r) (l : Close b y v) : Close (a + b) (x + y) (r + v) := by
  unfold Close at *
  rw [Nat.cast_add, mul_add, add_sub_add_comm]
  exact (abs_add_le ..).trans (add_le_add h l)

theorem Close.mul (h : Close a x r) (t : ℕ) : Close (t * a) (t * x) (t * r) := by
  unfold Close at *
  rw [Nat.cast_mul, mul_left_comm scale, ← mul_sub, abs_mul, Nat.abs_cast]
  exact mul_le_mul_of_nonneg_left h (by positivity)

theorem difference (a b : ℕ) : (distance a b : ℝ) = |(a : ℝ) - b| := by
  unfold distance
  rcases le_total b a with h|h
  · rw [Nat.sub_eq_zero_of_le h, add_zero, Nat.cast_sub h, abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast h))]
  rw [Nat.sub_eq_zero_of_le h, zero_add, Nat.cast_sub h, abs_sub_comm, abs_of_nonneg
    (sub_nonneg.mpr (by exact_mod_cast h))]

theorem Close.diff (h : Close a x r) (l : Close b y v) :
    Close (distance a b) |x - y| (r + v) := by
  unfold Close at *
  rw [difference, ← abs_of_pos scale_pos, ← abs_mul]
  refine (abs_abs_sub_abs_le ..).trans ?_
  rw [mul_sub, sub_sub_sub_comm]
  exact (abs_sub ..).trans (add_le_add h l)

def tap (m s : ℕ) (i : Row m) (j : Axis m) := sample m s i.val j.val

theorem data (h : accepts m s = true) (hg : Green g) (i j) :
    Close (tap m s i j) (g i j) 2 := accuracy h hg i j

theorem eVal (h : accepts m s = true) (hg : Green g) (i : Row m) (j : Axis m) :
    Close (tap m s i j + tap m s i.rev j) (top g i j) 4 :=
  ((data h hg _ _).add (data h hg _ _)).inc (by norm_num)

theorem fVal (h : accepts m s = true) (hg : Green g) (i : Row m) (j : Axis m) :
    Close (distance (tap m s i j) (tap m s i j.rev)) |side g i j| 4 :=
  ((data h hg _ _).diff (data h hg _ _)).inc (by norm_num)

def back (m s : ℕ) (i : Row m) (j : Axis m) :=
  if i = 0 then 0 else tap m s (prev i) j
def front (m s : ℕ) (i : Row m) (j : Axis m) :=
  if i = Fin.last m then 0 else tap m s (next i) j
def horiz (m s : ℕ) (i : Row m) (j : Axis m) :=
  distance (back m s i j + front m s i j + tap m s i.rev j.rev) (tap m s i j)
def vert (m s : ℕ) (i : Row m) (j : Axis m) :=
  distance (tap m s i (prev j) + tap m s i (next j) + tap m s i.rev j.rev) (tap m s i j)

theorem hVal (h : accepts m s = true) (hg : Green g) (i : Row m) (j : Axis m) :
    Close (horiz m s i j) |flow (E m, D m) (.inl (i, j))| 8 := by
  have a : Close (back m s i j) (if i = 0 then 0 else g (prev i) j) 2 := by
    unfold back
    split
    · norm_num [Close]
    exact data h hg _ _
  have b : Close (front m s i j) (if i = Fin.last m then 0 else g (next i) j) 2 := by
    unfold front
    split
    · norm_num [Close]
    exact data h hg _ _
  rw [hg.ED, strike, both]
  convert ((((a.add b).add (data h hg i.rev j.rev)).diff (data h hg i j)).inc
    (show (2 : ℝ) + 2 + 2 + 2 ≤ 8 by norm_num)) using 2
  ring

theorem vVal (h : accepts m s = true) (hg : Green g) (i : Row m) (j : Axis m) :
    Close (vert m s i j) |flow (E m, D m) (.inr (i, j))| 8 := by
  rw [hg.EDv, liftY]
  simp only [line, Bool.false_eq_true, false_and, if_false, add_zero]
  have e := ((data h hg i (prev j)).add (data h hg i (next j))).add (data h hg i.rev j.rev)
  convert (e.diff (data h hg i j)).inc (show (2 : ℝ) + 2 + 2 + 2 ≤ 8 by norm_num) using 2
  ring

end
end Fault.Grid.Pack

/- A 16-bit index proposes a genuine grid edge, including for malformed certificates. -/
namespace Fault.Grid.Pack

variable {m n k : ℕ}

variable {s t : ℕ}

def plain (m s : ℕ) (i : Row m) (j : Axis m) := tap m s i j + tap m s i.rev j
def cross (m s : ℕ) (i : Row m) (j : Axis m) := distance (tap m s i j) (tap m s i j.rev)

def xval (m s : ℕ) : Edge m → ℕ
  | .inl (i, j) => plain m s i j
  | .inr (i, j) => cross m s i j
def yval (m s : ℕ) : Edge m → ℕ
  | .inl (i, j) => cross m s i j
  | .inr (i, j) => plain m s i j
def zval (m s : ℕ) : Edge m → ℕ
  | .inl (i, j) => if m % 2 = 0 then cross m s i.rev j else horiz m s i j
  | .inr (i, j) => if m % 2 = 0 then plain m s i j.rev else vert m s i j

def decode (m k : ℕ) : Edge m :=
  let e : Slot m := (⟨k / 2 % (m + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩,
    ⟨k / 2 / (m + 1) % (m + 2), Nat.mod_lt _ (Nat.succ_pos _)⟩)
  if k % 2==1 then .inr e else .inl e

def predict (m s t : ℕ) (e : Edge m) :=
  (t * xval m s e + yval m s e, xval m s e + yval m s e + zval m s e)

theorem front_eq (m s) (i : Row m) (j : Axis m) :
    front m s i j = if i.val = m then 0 else sample m s (i.val + 1) j.val := by
  simp only [front, show i = Fin.last m ↔ i.val = m from Fin.ext_iff, tap, nxt]
  split
  · rfl
  rw [min_eq_right (by omega)]

theorem back_eq (m s) (i : Row m) (j : Axis m) :
    back m s i j = if i.val = 0 then 0 else sample m s (i.val - 1) j.val := by
  simp only [back, show i = 0 ↔ i.val = 0 from Fin.ext_iff, tap, Rim.left_val]

theorem estimate_eq (m s t k) : estimate m s t k = predict m s t (decode m k) := by
  have st (a : ℕ) : m + 2 - (a + 1) = m + 1 - a := by omega
  by_cases h : k % 2 = 1
  · simp only [estimate, predict, decode, beq_iff_eq, h, ite_true, xval, yval, zval,
      plain, cross, vert, tap, Fin.val_rev, st, Nat.add_sub_add_right, Rim.left_val, nxt, add_comm (distance _ _)]
  simp only [estimate, predict, decode, beq_iff_eq, h, ite_false, xval, yval, zval,
    plain, cross, horiz, front_eq, back_eq, tap, Fin.val_rev, st, Nat.add_sub_add_right]

end Fault.Grid.Pack

/- The score is a linear functional on the simplex of normalized absolute currents. -/
namespace Fault.Grid.Pack

variable {m n k : ℕ}

noncomputable section
variable {s t : ℕ} {g : Field m (m + 1)}
open Region

def num (t : ℕ) (e : Edge m) := (t : ℝ) * |current m e 0| + |current m e 1|
def den (e : Edge m) := |current m e 0| + |current m e 1| + |current m e 2|
def rank (t : ℕ) (e : Edge m) := num t e / den e
def pad (t : ℕ) := 32 * (t + 1)

theorem estimates (h : accepts m s = true) (hg : Green g) (e : Edge m) :
    Close (xval m s e) |current m e 0| 4 ∧ Close (yval m s e) |current m e 1| 4 ∧
    Close (zval m s e) |current m e 2| 8 := by
  rw [flow_test, flow_test, flow_test]
  change Close _ (magnitude e north) _ ∧ Close _ (magnitude e west) _ ∧
    Close _ |flow (if (m + 2) % 2 = 0 then B m else E m, D m) e| _
  have p : (m + 2) % 2 = 0 ↔ m % 2 = 0 := by omega
  rcases e with ⟨i, j⟩ | ⟨i, j⟩
  · simp only [xval, yval, zval, hg.north_h, hg.west_h, p]
    refine ⟨eVal h hg i j, fVal h hg i j, ?_⟩
    split
    · rw [hg.BD, abs_neg]
      exact (fVal h hg _ _).inc (by norm_num)
    exact hVal h hg _ _
  simp only [xval, yval, zval, hg.north_v, hg.west_v, p]
  refine ⟨fVal h hg i j, eVal h hg i j, ?_⟩
  split
  · rw [flow_transpose]
    change Close _ |flow (C m, D m) (.inl (i, j))| _
    rw [hg.CD, abs_of_pos (hg.bottom_pos ..)]
    exact (eVal h hg _ _).inc (by norm_num)
  exact vVal h hg _ _

theorem margins (h : accepts m s = true) (t : ℕ) (e : Edge m) :
    Close (predict m s t e).1 (num t e) (pad t) ∧
    Close (predict m s t e).2 (den e) (pad t) := by
  obtain ⟨g, hg⟩ := green_exists m
  obtain ⟨x, y, z⟩ := estimates h hg e
  refine ⟨((x.mul t).add y).inc ?_, ((x.add y).add z).inc ?_⟩ <;>
    push_cast [pad] <;> linarith only [Nat.cast_nonneg (α := ℝ) t]

theorem equal_rank {e f : Edge m} {u : ℝ} (hu : 0 < u)
    (w : ∀ i, current m e i ^ 2 = u * current m f i ^ 2) (t : ℕ) : rank t e = rank t f := by
  obtain ⟨a, ha, eq⟩ := absolute_factor hu w (visible m f)
  simp only [rank, num, den, eq, mul_left_comm (t : ℝ) a, ← mul_add]
  exact mul_div_mul_left _ _ ha.ne'

end
end Fault.Grid.Pack

/- The integer comparison between two interval endpoints implies strict order of the exact real scores. -/
namespace Fault.Grid.Pack

variable {m n k : ℕ}

noncomputable section
variable {s t : ℕ} {e f : Edge m}

theorem raw_order {a b : ℕ × ℕ}
    (h : ahead t a b = true)
    (u : Close a.1 (num t e) (pad t)) (v : Close a.2 (den e) (pad t))
    (w : Close b.1 (num t f) (pad t)) (z : Close b.2 (den f) (pad t)) :
    rank t e < rank t f := by
  simp only [ahead, Bool.and_eq_true, Nat.ble_eq] at h
  have h₁ : pad t < a.2 := h.1.1
  have h₂ : pad t < b.2 := h.1.2
  have h₃ : (a.1 + pad t) * (b.2 + pad t) < (b.1 - pad t) * (a.2 - pad t) := h.2
  have h₄ : pad t ≤ b.1 := by
    by_contra! ht
    rw [Nat.sub_eq_zero_of_le ht.le, zero_mul] at h₃
    exact Nat.not_lt_zero _ h₃
  have c : ((a.1 : ℝ) + pad t) * ((b.2 : ℝ) + pad t) < ((b.1 : ℝ) - pad t) * ((a.2 : ℝ) - pad t) := by
    have x := Nat.cast_lt (α := ℝ) |>.mpr h₃
    simpa only [Nat.cast_mul, Nat.cast_add, Nat.cast_sub h₁.le, Nat.cast_sub h₄] using x
  have e₁ : (pad t : ℝ) < a.2 := by exact_mod_cast h₁
  have e₂ : (pad t : ℝ) < b.2 := by exact_mod_cast h₂
  have e₄ : (pad t : ℝ) ≤ b.1 := by exact_mod_cast h₄
  have a₁ := abs_le.mp u
  have a₂ := abs_le.mp v
  have b₁ := abs_le.mp w
  have b₂ := abs_le.mp z
  have p : 0 < scale * den e := by linarith only [a₂.2, e₁]
  have q : 0 < scale * den f := by linarith only [b₂.2, e₂]
  rw [rank, rank, ← mul_div_mul_left _ _ scale_pos.ne', ← mul_div_mul_left (num t f) _ scale_pos.ne']
  apply (div_lt_div_iff₀ p q).mpr
  refine lt_of_le_of_lt (mul_le_mul ?_ ?_ q.le (by positivity)) (c.trans_le ?_)
  · linarith only [a₁.1]
  · linarith only [b₂.1]
  exact mul_le_mul (by linarith only [b₁.2]) (by linarith only [a₂.2])
    (sub_nonneg.mpr e₁.le) (by linarith only [b₁.2, e₄])

theorem ordered (h : accepts m s = true) {x y : ℕ}
    (l : ahead t (estimate m s t x) (estimate m s t y) = true) :
    rank t (decode m x) < rank t (decode m y) := by
  rw [estimate_eq, estimate_eq] at l
  exact raw_order l (margins h _ _).1 (margins h _ _).2 (margins h _ _).1 (margins h _ _).2

end
end Fault.Grid.Pack

/- Every strict increase consumes at least one distinct value. Chaining enough certified intervals
proves injectivity. -/
namespace Fault.Grid.Pack

variable {m n k : ℕ}

noncomputable section
variable {s t x y z d : ℕ}
open Finset

def levels (m t : ℕ) := univ.image (rank (m := m) t)

def below (m t x : ℕ) :=
  ((levels m t).filter (fun r => r < rank t (decode m x))).card

theorem gap (h : rank t (decode m x) < rank t (decode m y)) :
    below m t x < below m t y := by
  apply card_lt_card
  apply ssubset_def.mpr
  constructor
  · intro z hz
    obtain ⟨u, v⟩ := mem_filter.mp hz
    exact mem_filter.mpr ⟨u, v.trans h⟩
  intro b
  have e : rank t (decode m x) ∈ levels m t := mem_image_of_mem _ (mem_univ _)
  have p := b (mem_filter.mpr ⟨e, h⟩)
  exact lt_irrefl _ (mem_filter.mp p).2

theorem within (x : ℕ) : below m t x < (levels m t).card := by
  apply card_lt_card
  apply ssubset_def.mpr
  refine ⟨filter_subset .., fun b => ?_⟩
  have e : rank t (decode m x) ∈ levels m t := mem_image_of_mem _ (mem_univ _)
  exact lt_irrefl _ (mem_filter.mp (b e)).2

def Path (m t x y k : ℕ) := below m t x + k ≤ below m t y

theorem Path.add (h : Path m t x y k) (v : Path m t y z n) : Path m t x z (k + n) := by
  unfold Path at *
  omega

theorem Path.full (h : Path m t x y k) (u : k + 1 = 2 * ((m + 1) * (m + 2))) : Claim m := by
  have a : (levels m t).card = (univ : Finset (Edge m)).card := by
    refine le_antisymm card_image_le ?_
    rw [card_univ, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
      ← two_mul, ← u]
    have := within (m := m) (t := t) y
    unfold Path at h
    omega
  have z := card_image_iff.mp a
  apply (remaining m).mpr
  intro e f k hk he
  exact z (mem_univ e) (mem_univ f) (equal_rank hk he t)

theorem checks_step (m s t d k) :
    checks m s t d (k + 1) =
      (ahead t (estimate m s t (d % 65536)) (estimate m s t ((d >>> 16) % 65536)) &&
        checks m s t (d >>> 16) k) := rfl

theorem chain (h : accepts m s = true) (r : checks m s t d k = true) :
    Path m t (d % 65536) ((d >>> (16 * k)) % 65536) k := by
  induction k generalizing d with
  | zero => simp [Path]
  | succ k ih =>
    rw [checks_step] at r
    simp only [Bool.and_eq_true] at r
    have u := gap (ordered h r.1)
    have v := ih r.2
    unfold Path at v ⊢
    rw [Nat.mul_succ, add_comm (16 * k), Nat.shiftRight_add]
    omega

theorem part (h : accepts m s = true) (t x y k d : ℕ)
    (r : ((d % 65536 == x) && ((d >>> (16 * k)) % 65536 == y) && checks m s t d k) = true) :
    Path m t x y k := by
  simp only [Bool.and_eq_true, beq_iff_eq] at r
  rw [← r.1.1, ← r.1.2]
  exact chain h r.2

end
end Fault.Grid.Pack
