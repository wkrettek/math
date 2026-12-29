import GridFault.Green

/-!
# Radix encoding with no carry and a checked boundary residual
-/

noncomputable section

/- Nonnegative integers encode columns in base 2 ^ width. A proposed first column determines the
entire test. -/
namespace Fault.Grid.Pack

variable {m n k : ℕ}

def width (m : ℕ) := 3 * m + 106
def mag (m : ℕ) := 2^(3 * m + 102)
def err (m : ℕ) := 2^(3 * m + 6)
def atRow (w a j : ℕ) := (a >>> (w * j)) % 2^w
def many (w v : ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => v + (many w v n <<< w)
def full (m v : ℕ) := many (width m) v (m + 2)

def upward (m a : ℕ) := (a <<< width m) % (1 <<< (width m * (m + 2))) + a % 2^(width m)
def downward (m a : ℕ) :=
  (a >>> width m) + (atRow (width m) a (m + 1) <<< (width m * (m + 1)))
def charge (m a b : ℕ) := a + upward m b + downward m b
def cols (m seed i : ℕ) := Nat.rec (motive := fun _ => ℕ × ℕ) (mag m, seed)
  (fun _ v => (v.2, 4 * v.2 - charge m v.1 v.2)) i

theorem cols_step (m seed i : ℕ) : cols m seed (i + 1) =
    let v := cols m seed i
    (v.2, 4 * v.2 - charge m v.1 v.2) := rfl
def bits (m a R : ℕ) := (a &&& full m (2 * R - 1)) == a
def good (m seed i : ℕ) :=
  let y := cols m seed i
  let t := charge m y.1 y.2
  bits m y.2 (mag m) &&
    if i = m then
      let b := 4 * y.2 + full m (err m)
      (t ≤ b : Bool) && bits m (b - t) (err m)
    else (t ≤ 4 * y.2 : Bool)
def accepts (m seed : ℕ) := (List.range (m + 1)).all (good m seed)

end Fault.Grid.Pack

/- Arithmetic in base 2^w. Addition is digitwise whenever each digit sum lies below the base. -/
namespace Fault.Grid.Pack

variable {m n k : ℕ}

variable {w a b d j : ℕ}

theorem mag_pos (m) : 0 < mag m := by unfold mag; positivity

theorem epos (m) : 0 < err m := by unfold err; positivity

theorem size_eq (m) : 2^(width m) = 16 * mag m := by
  unfold width mag
  rw [show 3 * m + 106 = 3 * m + 102 + 4 by omega, pow_add, mul_comm]
  rfl

theorem size_le (m) : err m ≤ mag m := by
  unfold err mag
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem dz (w a) : atRow w a 0 = a % 2^w := by simp [atRow]

theorem ds (w a j) : atRow w a (j + 1) = atRow w (a / 2^w) j := by
  simp only [atRow, Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul, Nat.mul_succ,
    pow_add, mul_comm (2^(w * j))]

theorem inject (hd : d < 2^w) (b : ℕ) :
    atRow w (d + b * 2^w) 0 = d ∧ ∀ j, atRow w (d + b * 2^w) (j + 1) = atRow w b j := by
  rw [dz, mul_comm b, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hd]
  refine ⟨rfl, fun j => ?_⟩
  rw [ds, Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hd, zero_add]

theorem dv (hd : d < 2^w) (n j : ℕ) :
    atRow w (many w d n) j = if j < n then d else 0 := by
  induction n generalizing j with
  | zero => simp [many, atRow, Nat.shiftRight_eq_div_pow]
  | succ n ih =>
    rw [many, Nat.shiftLeft_eq]
    cases j with
    | zero => rw [(inject hd _).1, if_pos (Nat.succ_pos _)]
    | succ j => simp only [(inject hd _).2, ih, Nat.succ_lt_succ_iff]

theorem and_le (h : a &&& b = a) (w j : ℕ) : atRow w a j ≤ atRow w b j := by
  have e := congrArg (fun x => atRow w x j) h
  simp only [atRow, Nat.shiftRight_eq_div_pow, Nat.and_div_two_pow, Nat.and_mod_two_pow] at e ⊢
  exact le_trans (le_of_eq e.symm) Nat.and_le_right

theorem bounded (h : bits m a d = true) (hd : 0 < d) (l : d ≤ mag m)
    (j : ℕ) : atRow (width m) a j < 2 * d := by
  have e := and_le (beq_iff_eq.mp h : a &&& full m (2 * d - 1) = a) (width m) j
  rw [full, dv (by rw [size_eq]; omega)] at e
  split at e <;> omega

theorem beyond (h : bits m a d = true) (l : d ≤ mag m) (j : ℕ) (u : m + 2 ≤ j) :
    atRow (width m) a j = 0 := by
  have e := and_le (beq_iff_eq.mp h : a &&& full m (2 * d - 1) = a) (width m) j
  have := mag_pos m
  rw [full, dv (by rw [size_eq]; omega), if_neg (not_lt_of_ge u)] at e
  omega

theorem no_carry (h : ∀ i, i ≤ j → atRow w a i + atRow w b i < 2^w) :
    atRow w (a + b) j = atRow w a j + atRow w b j := by
  induction j generalizing a b with
  | zero =>
    have e := Nat.mod_eq_of_lt (h 0 le_rfl)
    simp only [dz] at *
    exact (Nat.add_mod _ _ _).trans e
  | succ j ih =>
    have e := h 0 (Nat.zero_le _)
    rw [dz, dz] at e
    rw [ds, ds, ds, Nat.add_div (by positivity), if_neg (not_le.mpr e), add_zero]
    apply ih
    intro i hi
    rw [← ds, ← ds]
    exact h _ (Nat.succ_le_succ hi)

/- Reflection at the two free boundaries of the rectangle. -/

theorem trim (a w : ℕ) (h : j < n) :
    atRow w (a % 2^(w * n)) j = atRow w a j := by
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (show j + 1 ≤ n by omega)
  have hs : w * n = w * j + (w + w * k) := by rw [hk]; ring
  simp only [atRow, Nat.shiftRight_eq_div_pow, hs, pow_add (2 : ℕ) (w * j),
    Nat.mod_mul_right_div_self, Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2
      (show w ≤ w + w * k by omega))]

theorem up (a : ℕ) (h : j < m + 2) :
    atRow (width m) (upward m a) j = atRow (width m) a (j - 1) := by
  let w := width m
  have r := inject (Nat.mod_lt a (show 0 < 2^w by positivity)) (a % 2^(w * (m + 1)))
  rw [upward, Nat.shiftLeft_eq, Nat.shiftLeft_eq, one_mul, add_comm,
    show width m * (m + 2) = w * (m + 1) + w by dsimp [w]; ring, pow_add, Nat.mul_mod_mul_right]
  cases j with
  | zero => exact r.1.trans (dz w a).symm
  | succ j => exact (r.2 j).trans (trim _ _ (by omega))

theorem last_block (w b : ℕ) (hb : b < 2^w) (h : j ≤ n) :
    atRow w (b <<< (w * n)) j = if j = n then b else 0 := by
  rw [Nat.shiftLeft_eq, atRow, Nat.shiftRight_eq_div_pow]
  rcases h.eq_or_lt with rfl|r
  · rw [Nat.mul_div_left _ (by positivity), Nat.mod_eq_of_lt hb, if_pos rfl]
  rw [if_neg (ne_of_lt r)]
  obtain ⟨k, e⟩ := Nat.exists_eq_add_of_le (show j + 1 ≤ n by omega)
  have hs : w * n = w * j + (w + w * k) := by rw [e]; ring
  rw [hs, pow_add, pow_add, ← mul_assoc, mul_comm b, mul_assoc,
    Nat.mul_div_cancel_left _ (by positivity)]
  exact Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_right (dvd_mul_right _ _) _)

theorem down_part (h : bits m a d = true) (l : d ≤ mag m) (u : j < m + 2) :
    atRow (width m) (a >>> width m) j +
      atRow (width m) (atRow (width m) a (m + 1) <<< (width m * (m + 1))) j =
      atRow (width m) a (min (m + 1) (j + 1)) := by
  rw [Nat.shiftRight_eq_div_pow, ← ds, last_block _ _ (by unfold atRow; exact Nat.mod_lt _ (by positivity))
    (by omega)]
  split
  · subst j
    rw [beyond h l _ (by omega), zero_add, min_eq_left (by omega)]
  rw [min_eq_right (by omega), add_zero]

theorem down (h : bits m a d = true) (l : d ≤ mag m) (u : j < m + 2) :
    atRow (width m) (downward m a) j = atRow (width m) a (min (m + 1) (j + 1)) := by
  rw [downward, no_carry, down_part h l u]
  intro r hr
  rw [down_part h l (by omega)]
  exact Nat.mod_lt _ (by positivity)

end Fault.Grid.Pack

/- The integer recurrence reads back without carries, including the reflected edge rows. -/
namespace Fault.Grid.Pack

variable {m n k : ℕ}

variable {a b u j : ℕ}
abbrev dig (m : ℕ) := atRow (width m)
def Low (m a : ℕ) := ∀ j, dig m a j < 2 * mag m

theorem thin (h : bits m a (mag m) = true) : Low m a :=
  bounded h (mag_pos _) le_rfl

theorem source (m j : ℕ) : dig m (mag m) j = if j = 0 then mag m else 0 := by
  have h : mag m < 2^(width m) := by rw [size_eq]; have := mag_pos m; omega
  have e := dv h 1 j
  simpa [many, Nat.shiftLeft_eq, Nat.lt_one_iff, dig] using e

theorem origin (m : ℕ) : Low m (mag m) := by
  intro j
  rw [source]
  have := mag_pos m
  split <;> omega

theorem four (h : Low m a) (j : ℕ) : dig m (4 * a) j = 4 * dig m a j := by
  have plus (k : ℕ) : dig m (a + a) k = dig m a k + dig m a k := by
    apply no_carry
    intro i _
    rw [size_eq]
    change dig m a i + dig m a i < _
    have := h i
    omega
  rw [show 4 * a = a + a + (a + a) by omega]
  apply Eq.trans (b := dig m (a + a) j + dig m (a + a) j)
  · apply no_carry
    intro i _
    change dig m (a + a) i + dig m (a + a) i < _
    rw [size_eq, plus]
    have := h i
    omega
  rw [plus]
  omega

theorem combined (a b c : ℕ) (h : ∀ i, i < m + 2 → dig m a i < 9 * mag m)
    (v : ∀ i, i < m + 2 → dig m b i < 2 * mag m) (z : ∀ i, i < m + 2 → dig m c i < 2 * mag m)
    (u : j < m + 2) :
    dig m (a + b + c) j = dig m a j + dig m b j + dig m c j := by
  have e (i : ℕ) (hi : i < m + 2) : dig m (a + b) i = dig m a i + dig m b i := by
    apply no_carry
    intro l hl
    change dig m a l + dig m b l < _
    rw [size_eq]
    have := h l (by omega)
    have := v l (by omega)
    omega
  rw [← e j u]
  apply no_carry
  intro l hl
  change dig m (a + b) l + dig m c l < _
  rw [size_eq, e l (by omega)]
  have := h l (by omega)
  have := v l (by omega)
  have := z l (by omega)
  omega

theorem charge_digit (h : Low m a) (v : bits m b (mag m) = true) (u : j < m + 2) :
    dig m (charge m a b) j =
    dig m a j + dig m b (j - 1) + dig m b (min (m + 1) (j + 1)) := by
  have h₁ (i : ℕ) (hi : i < m + 2) : dig m (upward m b) i < 2 * mag m :=
    (up _ hi).trans_lt (thin v _)
  have h₂ (i : ℕ) (hi : i < m + 2) : dig m (downward m b) i < 2 * mag m :=
    (down v le_rfl hi).trans_lt (thin v _)
  rw [charge, combined _ _ _ (fun i _ => by have := h i; omega) h₁ h₂ u]
  simp only [dig, up _ u, down v le_rfl u]

theorem move (h : Low m a) (v : bits m b (mag m) = true) (u : j < m + 2)
    (w : Low m k) :
    dig m (charge m a b + k) j =
    dig m a j + dig m b (j - 1) + dig m b (min (m + 1) (j + 1)) + dig m k j := by
  rw [← charge_digit h v u]
  apply no_carry
  intro i hi
  change dig m (charge m a b) i + dig m k i < _
  rw [size_eq, charge_digit h v (by omega)]
  have := h i
  have := thin v (i - 1)
  have := thin v (min (m + 1) (i + 1))
  have := w i
  omega

theorem right_pad (h : Low m a) (u : j < m + 2) :
    dig m (4 * a + full m (err m)) j = 4 * dig m a j + err m := by
  have e (i : ℕ) (hi : i < m + 2) : dig m (full m (err m)) i = err m := by
    rw [dig, full, dv (by rw [size_eq]; have := size_le m; have := mag_pos m; omega), if_pos hi]
  conv_rhs => rw [← e j u, ← four h]
  apply no_carry
  intro i hi
  change dig m (4 * a) i + dig m (full m (err m)) i < _
  rw [size_eq, four h, e i (by omega)]
  have := h i
  have := size_le m
  omega

end Fault.Grid.Pack

/- Every accepted integer array satisfies the local field equation exactly, except at the far end. -/
namespace Fault.Grid.Pack

variable {m n k : ℕ}

variable {i j s : ℕ}

def val (m s i j : ℕ) := dig m (cols m s i).2 j

theorem each (h : accepts m s = true) (hi : i ≤ m) : good m s i = true :=
  List.all_eq_true.mp h i (List.mem_range.mpr (Nat.lt_succ_of_le hi))

theorem valid (h : accepts m s = true) (hi : i ≤ m) :
    bits m (cols m s i).2 (mag m) = true := by
  have a := each h hi
  simp only [good, Bool.and_eq_true] at a
  exact a.1

theorem prior (h : accepts m s = true) (hi : i ≤ m) : Low m (cols m s i).1 := by
  cases i with
  | zero => exact origin _
  | succ i =>
    rw [cols_step]
    exact thin (valid h (Nat.le_of_succ_le hi))

theorem first (m s i j : ℕ) : dig m (cols m s i).1 j =
    if i = 0 then (if j = 0 then mag m else 0) else val m s (i - 1) j := by
  cases i with
  | zero => exact source m j
  | succ i => simp only [cols_step, Nat.succ_ne_zero, if_false, Nat.succ_sub_one, val]

def target (m s i j : ℕ) :=
  (if i = 0 then (if j = 0 then mag m else 0) else val m s (i - 1) j) +
  val m s i (j - 1) + val m s i (min (m + 1) (j + 1))

theorem inner (h : accepts m s = true) (hi : i < m) (hj : j < m + 2) :
    4 * val m s i j = target m s i j + val m s (i + 1) j := by
  have a := each h hi.le
  simp only [good, if_neg hi.ne, Bool.and_eq_true, decide_eq_true_eq] at a
  have b : charge m (cols m s i).1 (cols m s i).2 + (cols m s (i + 1)).2 =
      4 * (cols m s i).2 := by
    rw [cols_step]
    exact Nat.add_sub_of_le a.2
  have r := congrArg (fun k => dig m k j) b
  dsimp only at r
  rw [move (prior h hi.le) a.1 hj (thin (valid h hi)), first, four (thin a.1)] at r
  exact r.symm

theorem outer (h : accepts m s = true) (hj : j < m + 2) :
    ∃ x : ℕ, x < 2 * err m ∧ 4 * val m s m j + err m = target m s m j + x := by
  have a := each h (le_refl m)
  simp only [good, ite_true, Bool.and_eq_true, decide_eq_true_eq] at a
  let y := cols m s m
  let v := 4 * y.2 + full m (err m) - charge m y.1 y.2
  have b : charge m y.1 y.2 + v = 4 * y.2 + full m (err m) := Nat.add_sub_of_le a.2.1
  have t := bounded a.2.2 (epos m) (size_le m)
  have z : Low m v := fun j => (t j).trans_le (Nat.mul_le_mul_left _ (size_le m))
  have r := congrArg (fun k => dig m k j) b
  dsimp only [y] at r
  rw [move (prior h le_rfl) a.1 hj z, first, right_pad (thin a.1) hj] at r
  exact ⟨dig m v j, t j, r.symm⟩

end Fault.Grid.Pack

/- The acceptance test bounds the residual of the Green equation. Only the far edge can have a nonzero
residual. -/
namespace Fault.Grid.Pack

variable {m n k : ℕ}

noncomputable section

variable {s : ℕ} {g : Field m (m + 1)}

def table (m s : ℕ) : Field m (m + 1) := fun i j => val m s i.val j.val
def delta (s : ℕ) (g : Field m (m + 1)) : Field m (m + 1) :=
  fun i j => table m s i j - mag m * g i j

theorem nxt (i : Row m) : (next i).val = min m (i.val + 1) := by
  rw [Rim.right_val]
  split <;> omega

theorem both (f : Row m → ℝ) (i : Row m) :
    line true f i = 2 * f i - (if i = 0 then 0 else f (prev i)) -
      (if i = Fin.last m then 0 else f (next i)) := by
  simp only [line, true_and]
  split_ifs with a b b
  · rw [show prev i = i by rw [a, prev_zero], show next i = i by rw [b, next_last]]
    ring
  · rw [show prev i = i by rw [a, prev_zero]]
    ring
  · rw [show next i = i by rw [b, next_last]]
    ring
  ring

theorem residual (hg : Green g) (i : Row m) (j : Axis m) :
    rect false (delta s g) i j = 4 * (val m s i.val j.val : ℝ) -
      (target m s i.val j.val : ℝ) - (if i.val = m then 0 else
      (val m s (i.val + 1) j.val : ℝ)) := by
  unfold delta
  rw [rect_sub, Rim.times, hg, rect, both]
  have a : (0 : Row m) = i ↔ i.val = 0 := by rw [eq_comm, Fin.ext_iff]; rfl
  have b : (0 : Axis m) = j ↔ j.val = 0 := by rw [eq_comm, Fin.ext_iff]; rfl
  have c : i = Fin.last m ↔ i.val = m := Fin.ext_iff
  simp only [line, table, nxt, Rim.left_val, mass, a, b, c, target,
    Nat.cast_add, Nat.cast_ite, Nat.cast_zero, false_and, if_false, add_zero]
  simp only [show i = 0 ↔ i.val = 0 from Fin.ext_iff, Bool.false_eq_true, false_and, if_false, add_zero]
  rcases (Nat.le_of_lt_succ i.isLt).eq_or_lt with d|d
  · simp only [if_pos d]
    split_ifs <;> try omega
    all_goals ring
  simp only [if_neg d.ne, min_eq_right (show i.val + 1 ≤ m from d)]
  split_ifs <;> try omega
  all_goals ring

theorem bound (h : accepts m s = true) (hg : Green g) (i : Row m) (j : Axis m) :
    |rect false (delta s g) i j| ≤ if i = Fin.last m then (err m : ℝ) else 0 := by
  rw [residual hg]
  rcases (Nat.le_of_lt_succ i.isLt).eq_or_lt with a|a
  · rw [if_pos (show i = Fin.last m from Fin.ext a), if_pos a, a]
    obtain ⟨x, hx, b⟩ := outer h j.isLt
    have t : (x : ℝ) < 2 * (err m : ℝ) := by exact_mod_cast hx
    have w : 4 * (val m s m j.val : ℝ) + err m = (target m s m j.val : ℝ) + x := by exact_mod_cast b
    rw [abs_le]
    constructor <;> linarith only [t, w, Nat.cast_nonneg (α := ℝ) x]
  rw [if_neg (show i ≠ Fin.last m from fun e => a.ne (congrArg Fin.val e)), if_neg a.ne]
  have w : 4 * (val m s i.val j.val : ℝ) = (target m s i.val j.val : ℝ) +
      val m s (i.val + 1) j.val := by exact_mod_cast inner h a j.isLt
  rw [w, add_sub_cancel_left, sub_self, abs_zero]

end
end Fault.Grid.Pack
