import GridFault.Arithmetic.Integral
import GridFault.Odd.Slices
import GridFault.Parity.Moments

/-!
# Frequency selection on the two axes
-/

noncomputable section

/- Restore a reflecting column from its mean and its adjacent differences. -/
namespace Fault.Arithmetic.Slice
open Q2 Finset

open Grid
variable {m : ℕ}

def mean (m : ℕ) : Vec (m + 2) →ₗ[ℝ] ℝ where
  toFun v := (∑ i, v i) / ((m + 2 : ℕ) : ℝ)
  map_add' := by intro v w; simp only [Pi.add_apply, sum_add_distrib, add_div]
  map_smul' := by
    intro a v
    simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, RingHom.id_apply]
    ring

def prior (m : ℕ) : Vec (m + 1) →ₗ[ℝ] Vec (m + 2) where
  toFun v j := ∑ t : Row m, if t.val < j.val then v t else 0
  map_add' := by
    intro v w
    ext i
    simp only [Pi.add_apply, ite_add_ite, zero_add, ← sum_add_distrib]
  map_smul' := by
    intro a v
    ext i
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum, mul_ite, mul_zero]

theorem prior_step (v : Vec (m + 1)) (i : Row m) :
    prior m v i.succ = prior m v i.castSucc + v i := by
  let f (j : Axis m) (t : Row m) := if t.val < j.val then v t else 0
  have e (t : Row m) : f i.succ t = f i.castSucc t + (if t = i then v t else 0) := by
    simp only [f, Fin.val_succ, Fin.coe_castSucc, Fin.ext_iff]
    split_ifs <;> first | omega | ring
  change ∑ t, f i.succ t = ∑ t, f i.castSucc t + v i
  simp [e, sum_add_distrib]

theorem prior_deriv (v : Vec (m + 2)) (j : Axis m) :
    prior m (deriv m v) j = v 0 - v j := by
  induction j using Fin.induction with
  | zero => simp [prior]
  | succ i h =>
    rw [prior_step, h]
    change _ + (v i.castSucc - v i.succ) = _
    ring

def value (j : Axis m) : Vec (m + 1) →ₗ[ℝ] ℝ where
  toFun v := mean m (prior m v) - prior m v j
  map_add' := by intro v w; rw [map_add, map_add, Pi.add_apply]; ring
  map_smul' := by intro a v; simp [mul_sub]

theorem mean_const (a : ℝ) :
    mean m (fun _ => a) = a := by
  simp [mean, Fintype.card_fin]
  field_simp

theorem value_deriv (j : Axis m) (v : Vec (m + 2)) :
    value j (deriv m v) = v j - mean m v := by
  have e : prior m (deriv m v) = (fun _ => v 0) - v := funext (prior_deriv v)
  change mean m (prior m (deriv m v)) - prior m (deriv m v) j = _
  rw [e, map_sub, mean_const, Pi.sub_apply]
  ring

theorem value_reg (h : (m + 2) % 2 = 1) (j : Axis m) {v : Vec (m + 1)} (a : RV v) :
    Regular 2 (value j v) := by
  have b (i) : Regular 2 (prior m v i) := by
    change Regular 2 (∑ t : Row m, if t.val < i.val then v t else 0)
    apply Regular.sum
    intro t _
    split <;> [apply a; exact Regular.zero _]
  have q := (Regular.sum univ (fun i _ => b i)).div_odd (r := ((m + 2 : ℕ) : ℤ)) (by omega)
  rw [Int.cast_natCast] at q
  exact q.sub (b j)

def observe (j : Axis m) : Mat m →ₗ[ℝ] ℝ where
  toFun x := value j (act x (tip m))
  map_add' := by intro x y; rw [act_add, map_add]
  map_smul' := by intro r x; rw [act_scale, map_smul]; rfl

theorem observe_reg (h : (m + 2) % 2 = 1) (j : Axis m) (x : Mat m) (a : RC x) :
    Regular 2 (observe j x) := value_reg h j (a.ap (pulse_reg _ _))

/- Reversing the row order is the action of the Chebyshev reflection operator. -/

def back (m : ℕ) : Op m where
  toFun v j := v j.rev
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem mean_back (u : Vec (m + 2)) : mean m (back (m + 2) u) = mean m u := by
  change (∑ j : Axis m, u j.rev) / _ = (∑ j, u j) / _
  congr 1
  apply Fintype.sum_equiv (Function.Involutive.toPerm _ (fun j : Axis m => Fin.rev_rev j))
  intro i
  rfl

theorem back_deriv (u : Vec (m + 2)) :
    deriv m (back (m + 2) u) = -back (m + 1) (deriv m u) := by
  ext i
  change u i.castSucc.rev - u i.succ.rev = -(u i.rev.castSucc - u i.rev.succ)
  rw [Fin.rev_castSucc, Fin.rev_succ]
  ring

theorem turn_index {i l : ℕ} (e : l + i = m + 2) :
    turn m * P (key m) i = -P (key m) l := by
  have h := p_back (key m) i l
  rw [e, vanishes, turns] at h
  have d : (2 : Mat m) * half (Mat m) = 1 := half_eq
  calc
    _ = (2 * half (Mat m)) * (turn m * P (key m) i) := by rw [d, one_mul]
    _ = (2 * half (Mat m)) * (-P (key m) l) := by linear_combination -(half (Mat m)) * h
    _ = _ := by rw [d, one_mul]

theorem reflected (v : Vec (m + 1)) :
    act (turn m) v = -back (m + 1) v := by
  rw [← sum_pulse v, map_sum, ← Finset.sum_neg_distrib]
  unfold act
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul, map_smul, ← smul_neg]
  apply congrArg (fun x : Vec (m + 1) => v i • x)
  change act (turn m) (pulse _ _) = _
  rw [← along i.val i.isLt.le, ← act_mul, turn_index (l := i.rev.val + 1) (by
    rw [Fin.val_rev]; omega), act_neg, along _ i.rev.isLt.le, along _ i.isLt.le]
  ext j
  change -pulse (m + 1) i.rev.val j = -pulse (m + 1) i.val j.rev
  unfold pulse
  rw [Fin.val_rev, Fin.val_rev]
  split_ifs <;> first | omega | rfl

theorem observe_turn (j : Axis m) (x : Mat m) :
    observe j (turn m * x) = observe j.rev x := by
  let v := act x (tip m)
  let u := -prior m v
  have e : deriv m u = v := by
    ext i
    change -prior m v i.castSucc - -prior m v i.succ = v i
    rw [prior_step]; ring
  change value j (act (turn m) v) = value j.rev v
  rw [reflected, ← e, ← back_deriv, value_deriv, value_deriv, mean_back]
  rfl

/- The reflected adjacency preserves the mean after division by two. -/

abbrev loopHalf (m : ℕ) := half _ * Kp (m + 2)
abbrev shift (m : ℕ) := 4 - key m
abbrev reflect (m : ℕ) := A (m + 2) 1

theorem mean_loop (v : Vec (m + 2)) :
    mean m (act (Kp (m + 2)) v) = 2 * mean m v := by
  have z : ∑ j : Axis m, line false v j = 0 := by
    simp only [line, Bool.false_eq_true, false_and, if_false, add_zero, sum_add_distrib]
    rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc (fun j => v j - v (next j))]
    simp only [prev_zero, prev_succ, next_cast, next_last, sub_self, add_zero, zero_add,
      ← sum_add_distrib, sub_add_sub_cancel, sum_const_zero]
  change (∑ j, act _ _ j) / _ = 2 * ((∑ j, v j) / _)
  simp_rw [loop]
  rw [sum_sub_distrib, z, sub_zero, ← Finset.mul_sum]
  ring

theorem mean_source (m : ℕ) : mean m (pulse (m + 2) 0) = 1 / ((m + 2 : ℕ) : ℝ) := by
  change (∑ j : Axis m, if j.val = 0 then (1 : ℝ) else 0) / _ = _
  simp [← Fin.ext_iff]

theorem mean_step (v : Vec (m + 2)) :
    mean m (act (reflect m) v) = 2 * mean m v := by
  rw [reflect, Q2.A, act_sub, act_four, map_sub, map_smul, smul_eq_mul]
  have h := mean_loop v
  unfold Kp at h
  rw [h]
  ring

theorem mean_P (v : Vec (m + 2)) (i : ℕ) :
    mean m (act (P (reflect m) i) v) = (i : ℝ) * mean m v := by
  induction i using twoStep with
  | z => simp
  | s => simp
  | h j a b =>
    rw [P2, act_sub, act_mul, map_sub, mean_step, a, b]
    push_cast
    ring

theorem mean_Q (v : Vec (m + 2)) (i : ℕ) :
    mean m (act (Q (reflect m) i) v) = 2 * mean m v := by
  induction i using twoStep with
  | z => simp
  | s => exact mean_step v
  | h j a b =>
    rw [Q2step, act_sub, act_mul, map_sub, mean_step, a, b]
    ring

theorem pass_A (v : Vec (m + 2)) :
    act (shift m) (deriv m v) = deriv m (act (reflect m) v) := by
  rw [shift, reflect, Q2.A, act_sub, act_sub, act_four, act_four, pass, map_sub, map_smul]

theorem pass_AP (i : ℕ) (v : Vec (m + 2)) :
    act (P (shift m) i) (deriv m v) = deriv m (act (P (reflect m) i) v) := by
  induction i using twoStep with
  | z => rw [P0, P0, act_zero, act_zero, map_zero]
  | s => rfl
  | h j a b => rw [P2, P2, act_sub, act_sub, act_mul, act_mul, b, a, pass_A, map_sub]

theorem pass_AQ (i : ℕ) (v : Vec (m + 2)) :
    act (Q (shift m) i) (deriv m v) = deriv m (act (Q (reflect m) i) v) := by
  induction i using twoStep with
  | z => rw [Q0, Q0, act_two, act_two, map_smul]
  | s => exact pass_A v
  | h j a b => rw [Q2step, Q2step, act_sub, act_sub, act_mul, act_mul, b, a, pass_A, map_sub]

/- Outside the first j rows the j-th moment vanishes before the mean is removed. -/

theorem transport (m k : ℕ) :
    act ((halfKey m)^k) (tip m) =
      deriv m (act ((loopHalf m)^k) (pulse (m + 2) 0)) ∧
    mean m (act ((loopHalf m)^k) (pulse (m + 2) 0)) = 1 / ((m + 2 : ℕ) : ℝ) ∧
    Band k (act ((loopHalf m)^k) (pulse (m + 2) 0)) := by
  induction k with
  | zero =>
    rw [pow_zero, pow_zero, act_one, act_one]
    exact ⟨(first_deriv m).symm, mean_source m, Band.head _⟩
  | succ k ih =>
    obtain ⟨h, e, b⟩ := ih
    rw [pow_succ', pow_succ', act_mul, act_mul, h]
    let v := act ((loopHalf m)^k) (pulse (m + 2) 0)
    have a : act (loopHalf m) v = (1 / 2 : ℝ) • act (Kp (m + 2)) v := by
      rw [loopHalf, act_mul]
      exact act_real
    change act (halfKey m) (deriv m v) = deriv m (act (loopHalf m) v) ∧
       mean m (act (loopHalf m) v) = _ ∧ Band _ (act (loopHalf m) v)
    rw [a, halfKey, act_mul, pass, map_smul, map_smul, smul_eq_mul, mean_loop]
    refine ⟨act_real, ?_, ?_⟩
    · change mean m v = _ at e
      rw [e]
      ring
    · intro j h
      change (1 : ℝ) / 2 * path (m + 2) 1 v j = _
      rw [show path (m + 2) 1 v j = 0 from b.path_step 1 j h, mul_zero]

theorem far (j : Axis m) {k : ℕ} (h : k < j.val) :
    observe j ((halfKey m)^k) = -(1 / ((m + 2 : ℕ) : ℝ)) := by
  obtain ⟨a, e, b⟩ := transport m k
  change value j (act _ _) = _
  rw [a, value_deriv, b j h, e, zero_sub]

theorem odd_mean (h : (m + 2) % 2 = 1) :
    Modulo 2 1 (-(1 / ((m + 2 : ℕ) : ℝ))) 1 := by
  have a := (Regular.nat 2 ((m + 2) / 2 + 1)).div_odd (r := ((m + 2 : ℕ) : ℤ)) (by omega)
  rw [Int.cast_natCast] at a
  refine ⟨_, a.neg, ?_⟩
  have q := congrArg (fun u : ℕ => (u : ℝ)) (show 2 * ((m + 2) / 2 + 1) = (m + 2) + 1 by omega)
  norm_num at q ⊢
  field_simp
  rw [q]
  ring

def Window.sample (s : Window m) (h : (m + 2) % 2 = 1) (j : Axis m) {k : ℕ}
    (hj : k < j.val) : Sample s.f (halfKey m) k where
  val := observe j
  reg := observe_reg h j
  head := fun i u => by rw [far j (lt_of_le_of_lt u hj)]; exact odd_mean h
  unit := s.zt

theorem far_Q (j : Axis m) {k : ℕ} (h : k < j.val) :
    observe j (Q (shift m) k) = -2 * (1 / ((m + 2 : ℕ) : ℝ)) := by
  change value j (act _ (tip m)) = _
  rw [← first_deriv, pass_AQ, value_deriv, mean_Q, mean_source]
  rw [show act (Q (reflect m) k) (pulse (m + 2) 0) j = 0 from Band.Q_head _ _ _ j h]
  ring

theorem far_KQ (j : Axis m) {k : ℕ} (h : k + 1 < j.val) :
    observe j (key m * Q (shift m) k) = -4 * (1 / ((m + 2 : ℕ) : ℝ)) := by
  change value j (act _ (tip m)) = _
  rw [← first_deriv, act_mul, pass_AQ, pass, value_deriv, mean_loop, mean_Q, mean_source]
  rw [show act (Kp (m + 2)) (act (Q (reflect m) k) (pulse (m + 2) 0)) j = 0 from
    (Band.Q_head _ _ _).path_step 1 j h]
  ring

end Fault.Arithmetic.Slice

/- Propagate the physical Green column from the far boundary. -/
namespace Fault.Arithmetic.Slice
open Q2 Finset

open Grid
variable {m : ℕ}

variable {g : Field m (m + 1)}

def column (g : Field m (m + 1)) : ℕ → Vec (m + 2)
  | 0 => 0
  | i + 1 => if h : i ≤ m then g (Fin.rev ⟨i, Nat.lt_succ_of_le h⟩) else pulse (m + 2) 0

theorem at_col (g : Field m (m + 1)) (i : Row m) :
    column g (i.val + 1) = g i.rev := by rw [column, dif_pos (show i.val ≤ m from Nat.le_of_lt_succ i.isLt)]

theorem after_col (g : Field m (m + 1)) (i : Row m) :
    column g (i.val + 2) = if i.rev = 0 then pulse (m + 2) 0 else g (prev i.rev) := by
  induction i using Fin.lastCases with
  | last => simp [column, Fin.rev_last]
  | cast i =>
    change column g (i.succ.val + 1) = _
    rw [at_col]; simp [Fin.rev_succ, Fin.rev_castSucc, Fin.succ_ne_zero]

theorem before_col (g : Field m (m + 1)) (i : Row m) :
    column g i.val = if i.rev = Fin.last m then 0 else g (next i.rev) := by
  induction i using Fin.cases with
  | zero => simp [column]
  | succ i => rw [Fin.val_succ, ← Fin.coe_castSucc i, at_col]
              simp [Fin.rev_succ, Fin.rev_castSucc, Fin.castSucc_ne_last]

theorem column_step (hg : Green g) (i : Row m) :
    column g (i.val + 2) = act (reflect m) (column g (i.val + 1)) - column g i.val := by
  rw [after_col, before_col, at_col, reflect, Q2.A, act_sub, act_four]
  ext j
  have e := hg i.rev j
  unfold rect at e
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  have l := loop (g i.rev) j
  unfold Kp at l
  rw [l]
  by_cases a : i.rev = 0
  · simp only [line, true_and, a, if_true, prev_zero, mass, eq_self_iff_true, true_and] at e ⊢
    have q : pulse (m + 2) 0 j = (if 0 = j then (1 : ℝ) else 0) := by
      simp [pulse, ← Fin.ext_iff, eq_comm]
    rw [q]
    by_cases b : (0 : Row m) = Fin.last m
    · have v : next (0 : Row m) = 0 := by rw [b, next_last]
      simp only [v, if_pos b, Pi.zero_apply] at e ⊢
      linarith
    · simp only [if_neg b] at e ⊢
      linarith
  · have z : (0 : Row m) ≠ i.rev := Ne.symm a
    simp only [line, true_and, if_neg a, mass, z, false_and, if_false] at e ⊢
    by_cases b : i.rev = Fin.last m
    · rw [b] at e ⊢
      simp only [next_last, if_true, Pi.zero_apply] at e ⊢
      linarith
    · simp only [if_neg b] at e ⊢
      linarith

theorem extend_columns (hg : Green g) (r : ℕ) (hr : r ≤ m + 2) :
    column g r = act (P (reflect m) r) (g (Fin.last m)) := by
  induction r using twoStep with
  | z => rfl
  | s =>
    change column g ((0 : Row m).val + 1) = _
    rw [at_col, Fin.rev_zero]; rfl
  | h r a b =>
    have t : column g (r + 2) = act (reflect m) (column g (r + 1)) - column g r := column_step hg ⟨r, by omega⟩
    rw [t, a (by omega), b (by omega), P2, ← act_mul, ← act_sub]

theorem source (hg : Green g) :
    act (P (reflect m) (m + 2)) (g (Fin.last m)) = pulse (m + 2) 0 := by
  rw [← extend_columns hg _ le_rfl, column, dif_neg (by omega)]

theorem expanded (hg : Green g) (i : Row m) :
    g i = act (P (reflect m) (i.rev.val + 1)) (g (Fin.last m)) := by
  rw [← extend_columns hg _ (by omega), at_col, Fin.rev_rev]

theorem mean_g (hg : Green g) (i : Row m) :
    ((m + 2 : ℕ) : ℝ) * mean m (g i) = ((i.rev.val + 1 : ℕ) : ℝ) * (1 / ((m + 2 : ℕ) : ℝ)) := by
  have h := mean_P (g (Fin.last m)) (m + 2)
  rw [source hg, mean_source] at h
  rw [expanded hg i, mean_P, h]
  ring

theorem start_end (hg : Green g) :
    act (P (shift m) (m + 2)) (deriv m (g (Fin.last m))) = tip m := by
  rw [pass_AP, source hg, first_deriv]

theorem from_end (hg : Green g) (i : Row m) :
    deriv m (g i) = act (P (shift m) (i.rev.val + 1)) (deriv m (g (Fin.last m))) := by
  rw [pass_AP]
  exact congrArg (deriv m) (expanded hg i)

end Fault.Arithmetic.Slice

/- Invert the transfer polynomial on the space of adjacent differences. -/
namespace Fault.Arithmetic.Slice
open Q2 Finset

open Grid
variable {m : ℕ}

structure Filter (m : ℕ) extends Window m where
  l : Mat m
  a : Mat m
  l_series : Series2 f l
  a_series : Series2 f a
  l_close : Close f 4 (l - (1 + f.t + f.t^3))
  a_close : Close f 2 (a - (1 + f.t))
  solve : P (Slice.shift m) (m + 2) * (turn m * (halfKey m)^2 * l) = -2 * ((m + 2 : ℕ) : Mat m)
  reflect : Q (Slice.shift m) (m + 2) * (turn m * (halfKey m)^2 * l) =
    -2 * (halfKey m)^2 * (l + 2 * f.t^2 * a)

theorem filter_exists (h : (m + 2) % 2 = 1) (s : 4 < m + 2) : Nonempty (Filter m) := by
  let n := m + 2
  obtain ⟨f⟩ := window h
  let v := total f.f.t f.w n 0
  let u := (n : Mat m)^2 * total f.f.t f.w n 1
  obtain ⟨_, l, lc, iv⟩ := total_unit (n := n) f.series f.eq (by unfold n; omega)
  have c := close_inverse f.series f.eq s lc iv
  obtain ⟨us, dc⟩ := close_A f.series f.eq h (by omega)
  refine ⟨⟨f, l, l * u, lc, lc.mul us, c, c.second lc dc, ?_, ?_⟩⟩
  · have q := shiftedP (by omega) (vanishes m) (turns m) f.unit f.eq
    rw [show Slice.shift m = -(key m - 4) by unfold Slice.shift; ring, Pneg, (Nat.odd_iff.mpr h).neg_one_pow,
      neg_neg, one_mul, q]
    calc
      _ = -2 * (n : Mat m) * (turn m)^2 * (halfKey m * f.f.t)^2 * (v * l) := by unfold v n; ring
      _ = _ := by rw [turn_sq, f.zt, show v * l = 1 from iv]; ring
  · have q := shiftedQ (by omega) (vanishes m) (turns m) f.unit f.eq
    rw [show Slice.shift m = -(key m - 4) by unfold Slice.shift; ring, Qneg, (Nat.odd_iff.mpr h).neg_one_pow, q]
    calc
      _ = -2 * (turn m)^2 * (halfKey m)^2 * (l + 2 * f.f.t^2 * (l * u)) := by unfold u n; ring
      _ = _ := by rw [turn_sq]; ring

def Filter.mass (p : Filter m) := p.l + 2 * p.f.t^2 * p.a

theorem Filter.reg (p : Filter m) : Series2 p.f p.mass :=
  p.l_series.add (((Series2.lit p.f 2).mul (Series2.var.pow 2)).mul p.a_series)

/- Apply the two transfer formulas to the actual Dirichlet Green column. -/

abbrev zig (i : ℕ) (m : ℕ) : Mat m := (-1)^i * P (edge (halfKey m)) i
def Filter.right (p : Filter m) := turn m * (halfKey m)^2 * p.l

theorem reverseP (i : ℕ) : P (shift m) i = -zig i m := by
  have e : shift m = -edge (halfKey m) := by unfold shift edge; rw [double_key]; ring
  rw [e, Pneg, zig, neg_mul]

theorem Filter.front (p : Filter m) (i l : ℕ) (e : l + i = m + 2) :
    -P (shift m) l * p.right =
       ((m + 2 : ℕ) : Mat m) * Q (shift m) i + zig i m * (halfKey m)^2 * p.mass := by
  have h := p_back (shift m) i l
  rw [e, reverseP i] at h
  have q : P (shift m) (m + 2) * p.right = -2 * ((m + 2 : ℕ) : Mat m) := p.solve
  have r : Q (shift m) (m + 2) * p.right = -2 * (halfKey m)^2 * p.mass := p.reflect
  have j := congrArg (· * p.right) h
  dsimp only at j
  rw [sub_mul, mul_assoc, mul_right_comm (Q _ _) _ p.right, q, r] at j
  have a : (2 : Mat m) * half (Mat m) = 1 := half_eq
  linear_combination half (Mat m) * j -
    (-P (shift m) l * p.right -
      (((m + 2 : ℕ) : Mat m) * Q (shift m) i + zig i m * (halfKey m)^2 * p.mass)) * a

theorem scaleNat (d : ℕ) (v : Vec (m + 1)) :
    act (d : Mat m) v = (d : ℝ) • v := by
  rw [show (d : Mat m) = castR (d : ℝ) by unfold castR; rw [map_natCast], act_real]

variable {g : Field m (m + 1)}

theorem act_neg_v (x : Mat m) (v : Vec (m + 1)) : act x (-v) = -act x v := map_neg _ _

theorem core (hg : Green g) (p : Filter m) (i : Row m) :
    (2 * ((m + 2 : ℕ) : ℝ)) • deriv m (g i) =
      act (-P (shift m) (i.rev.val + 1) * p.right) (tip m) := by
  have e : P (shift m) (m + 2) * p.right = -2 * ((m + 2 : ℕ) : Mat m) := p.solve
  rw [from_end hg i, ← start_end hg, ← act_mul, mul_assoc,
      mul_comm p.right, e, act_mul, act_neg, act_mul, act_neg, act_two, scaleNat,
      act_neg_v, neg_neg, act_scale_v, act_scale_v, smul_smul]

theorem front (hg : Green g) (p : Filter m) (i : Row m) :
    (2 * ((m + 2 : ℕ) : ℝ)) • deriv m (g i) =
      act (((m + 2 : ℕ) : Mat m) * Q (shift m) (i.val + 1) +
        zig (i.val + 1) m * (halfKey m)^2 * p.mass) (tip m) := by
  rw [core hg p i, p.front (i.val + 1) _ (by rw [Fin.val_rev]; omega)]

theorem rear (hg : Green g) (p : Filter m) (i : Row m) :
    (2 * ((m + 2 : ℕ) : ℝ)) • deriv m (g i.rev) =
      act (turn m * (zig (i.val + 1) m * (halfKey m)^2 * p.l)) (tip m) := by
  rw [core hg p i.rev, Fin.rev_rev, reverseP, Filter.right]
  apply congrArg (fun x : Mat m => act x (tip m))
  ring

end Fault.Arithmetic.Slice

/- Currents in the central wedge after restoring the constant frequency. -/
namespace Fault.Arithmetic.Slice
open Q2 Finset

open Grid
variable {m : ℕ}

variable {g : Field m (m + 1)} {i : Row m} {j : Axis m}

theorem castval (v : Mat m →ₗ[ℝ] ℝ) (n : ℕ) (x : Mat m) :
    v (n * x) = (n : ℝ) * v x := by
  rw [show (n : Mat m) = cs (n : ℝ) by unfold cs; rw [map_natCast], cs, ← Algebra.smul_def,
    map_smul, smul_eq_mul]

abbrev size (m : ℕ) := ((m + 2 : ℕ) : ℝ)
def offset (i : Row m) := 2 * ((i.val + 1 : ℕ) : ℝ) * (1 / size m)

theorem offset_sum (i : Row m) : offset i + offset i.rev = 2 := by
  have h := congrArg (fun u : ℕ => (u : ℝ)) (show (i.val + 1) + (i.rev.val + 1) = m + 2 by
    rw [Fin.val_rev]; omega)
  dsimp only at h
  rw [Nat.cast_add] at h
  have p : size m ≠ 0 := by unfold size; positivity
  change _ = size m at h
  unfold offset
  rw [← add_mul, ← mul_add, h]
  field_simp

theorem read_front (hg : Green g) (p : Filter m) (h : i.val + 1 < j.val) :
    (2 * size m) * g i j = -offset i +
      observe j (zig (i.val + 1) m * (halfKey m)^2 * p.mass) := by
  have a := congrArg (value j) (front hg p i)
  rw [map_smul, smul_eq_mul, value_deriv] at a
  change (2 * size m) * (g i j - mean m (g i)) =
    observe j (((m + 2 : ℕ) : Mat m) * Q (shift m) (i.val + 1) + _) at a
  rw [map_add, castval, far_Q j h] at a
  have t : size m * (1 / size m) = 1 := by unfold size; field_simp
  have b := mean_g hg i
  have c := offset_sum i
  unfold offset at c ⊢
  unfold size at *
  linarith only [a, b, c, t]

theorem read_rear (hg : Green g) (p : Filter m) (i : Row m) (j : Axis m) :
    (2 * size m) * g i.rev j = offset i +
      observe j.rev (zig (i.val + 1) m * (halfKey m)^2 * p.l) := by
  have a := congrArg (value j) (rear hg p i)
  rw [map_smul, smul_eq_mul, value_deriv] at a
  change (2 * size m) * (g i.rev j - mean m (g i.rev)) =
    observe j (turn m * _) at a
  rw [observe_turn] at a
  have b := mean_g hg i.rev
  rw [Fin.rev_rev] at b
  unfold offset size
  unfold size at a
  linarith only [a, b]

theorem read_loop (hg : Green g) (p : Filter m) (h : i.val + 1 + 1 < j.val) :
    (2 * size m) * act (Kp (m + 2)) (g i) j = -2 * offset i +
      2 * observe j (zig (i.val + 1) m * (halfKey m)^3 * p.mass) := by
  have a := congrArg (fun v => value j (act (key m) v)) (front hg p i)
  dsimp only at a
  rw [act_scale_v, pass, map_smul, smul_eq_mul, value_deriv, mean_loop, ← act_mul] at a
  change (2 * size m) * (_ - 2 * mean m (g i)) =
    observe j (key m * (((m + 2 : ℕ) : Mat m) * Q (shift m) (i.val + 1) +
      zig (i.val + 1) m * (halfKey m)^2 * p.mass)) at a
  have e (w : Mat m) : key m * (w * (halfKey m)^2 * p.mass) =
      2 * (w * (halfKey m)^3 * p.mass) := by
    conv_lhs => lhs; rw [← double_key m]
    ring
  rw [mul_add, e, map_add, tmul, mul_left_comm (key m), castval, far_KQ j h] at a
  have t : size m * (1 / size m) = 1 := by unfold size; field_simp
  have b := mean_g hg i
  have c := offset_sum i
  unfold offset at c ⊢
  unfold size at *
  linarith only [a, b, c, t]

end Fault.Arithmetic.Slice

/- Reduce the full path transfer modulo two after multiplying by 8n. -/
namespace Fault.Arithmetic.Slice
open Q2 hiding B C

open Grid
variable {m : ℕ}

structure Same (x y : Mat m) : Prop where
  reg : RC x
  delta : ∃ r, RC r ∧ x = y + 2 * r

namespace Same
variable {x y a b : Mat m}

theorem self (h : RC x) : Same x x := ⟨h, 0, RC.zero, by ring⟩

theorem mul (h : Same x y) (g : Same a b) : Same (x * a) (y * b) := by
  obtain ⟨p, u, e⟩ := h.delta
  obtain ⟨q, v, f⟩ := g.delta
  exact ⟨h.reg.mul g.reg, x * q + p * a - 2 * p * q,
    ((h.reg.mul v).add (u.mul g.reg)).sub (((RC.lit 2).mul u).mul v), by rw [e, f]; ring⟩

theorem sub (h : Same x y) (g : Same a b) : Same (x - a) (y - b) := by
  obtain ⟨p, u, e⟩ := h.delta
  obtain ⟨q, v, f⟩ := g.delta
  exact ⟨h.reg.sub g.reg, p - q, u.sub v, by rw [e, f]; ring⟩

theorem flip (h : Same x y) : Same (-x) y := by
  obtain ⟨p, u, e⟩ := h.delta
  exact ⟨h.reg.neg, p - x, u.sub h.reg, by rw [e]; ring⟩

theorem sine (h : Same x y) (n : ℕ) : Same (P x n) (P y n) := by
  induction n using twoStep with
  | z => exact self RC.zero
  | s => exact self RC.one
  | h n u v => rw [P2, P2]; exact (h.mul v).sub u

end Same

theorem shift_same (m : ℕ) : Same (shift m) (key m) :=
  ⟨(RC.lit 4).sub (key_reg m), 2 - key m, (RC.lit 2).sub (key_reg m), by unfold shift; ring⟩

theorem q_reg (m n : ℕ) : RC (Q (shift m) n) := by
  rw [q_from_p]
  have h := shift_same m
  exact ((RC.lit 2).mul (h.sine (n + 1)).reg).sub (h.reg.mul (h.sine n).reg)

theorem zig_same (m n : ℕ) : Same (zig n m) (P (key m) n) := by
  have h := ((shift_same m).sine n).flip
  rwa [reverseP, neg_neg] at h

theorem Filter.near_one (p : Filter m) : Same p.l 1 ∧ Same p.mass 1 := by
  obtain ⟨u, v, a, b, e⟩ := p.l_close.down.down.down
  obtain ⟨t, r, f⟩ := p.f.twice
  let w := u + t * (1 + p.f.t^2 + v)
  have c : RC w := a.reg.add (r.mul ((RC.one.add (p.f.reg.pow 2)).add b.reg))
  have h : p.l = 1 + 2 * w := by
    rw [pow_one] at e
    rw [sub_eq_iff_eq_add.mp e]
    unfold w
    rw [f]
    ring
  exact ⟨⟨p.l_series.reg, w, c, h⟩, p.reg.reg, w + p.f.t^2 * p.a,
    c.add ((p.f.reg.pow 2).mul p.a_series.reg), by rw [Filter.mass, h]; ring⟩

theorem congr_observe (ho : (m + 2) % 2 = 1) (j : Axis m) (n : ℕ) {l : Mat m}
    (u : Same l 1) :
    ∃ y, Regular 2 y ∧
      4 * observe j (zig n m * (halfKey m)^2 * l) =
      observe j ((key m)^2 * P (key m) n) + 2 * y := by
  obtain ⟨d, v, e⟩ := ((Same.self ((key_reg m).pow 2)).mul ((zig_same m n).mul u)).delta
  rw [mul_one] at e
  refine ⟨_, observe_reg ho j _ v, ?_⟩
  rw [← tmul, ← map_add, ← e, show (key m)^2 * (zig n m * l) =
    2 * (2 * (zig n m * (halfKey m)^2 * l)) by rw [← double_key]; ring, tmul, tmul]
  ring

end Fault.Arithmetic.Slice

/- At every cut the first parity of 8n times the mixed Green function is determined by a short path walk. -/
namespace Fault.Arithmetic.Slice
open Q2 hiding B C

open Grid
variable {m : ℕ}

private theorem two : Regular 2 2 := by simpa using Regular.nat 2 2

private theorem four : Regular 2 4 := by simpa using Regular.nat 2 4

def walk (m x : ℕ) := act (Kp (m + 2)) (act (Kp (m + 2)) (block (m + 2) x))

theorem observe_walk (ho : (m + 2) % 2 = 1) (j : Axis m) (i : Row m) :
    ∃ y, Regular 2 y ∧ observe j ((key m)^2 * P (key m) (i.val + 1)) =
        walk m (i.val + 1) j + 2 * y := by
  let b := block (m + 2) (i.val + 1)
  have a : RV b := by
    intro t
    unfold b block
    split <;> [exact Regular.one _; exact Regular.zero _]
  have q := (odd_mean ho).regular.neg
  rw [neg_neg] at q
  have u : Regular 2 (mean m b) := by
    change Regular 2 ((∑ t, b t) / ((m + 2 : ℕ) : ℝ))
    rw [div_eq_mul_one_div]
    exact (Regular.sum _ (fun i _ => a i)).mul q
  refine ⟨_, (two.mul u).neg, ?_⟩
  change value j (act _ (tip m)) = _
  rw [sq, act_mul, act_mul, ← first_deriv m, pass_P, pass, pass, value_deriv, mean_loop, mean_loop]
  rw [show act (P (Kp (m + 2)) (i.val + 1)) (pulse (m + 2) 0) = b from P_head _ _ (by omega)]
  unfold walk
  dsimp only [b]
  ring

theorem boundary_digit {g : Field m (m + 1)} (hg : Green g) (ho : (m + 2) % 2 = 1)
    (p : Filter m) (i : Row m) (j : Axis m) :
    ∃ y, Regular 2 y ∧ 8 * size m * g i j = walk m (i.val + 1) j + 2 * y := by
  have a := congrArg (value j) (front hg p i)
  rw [map_smul, smul_eq_mul, value_deriv] at a
  change (2 * size m) * (g i j - mean m (g i)) =
    observe j (((m + 2 : ℕ) : Mat m) * Q (shift m) (i.val + 1) + _) at a
  rw [map_add, castval] at a
  obtain ⟨u, ru, eu⟩ := congr_observe ho j (i.val + 1) p.near_one.2
  obtain ⟨v, rv, ev⟩ := observe_walk ho j i
  have q := (odd_mean ho).regular.neg
  rw [neg_neg] at q
  have t := observe_reg ho j _ (q_reg m (i.val + 1))
  refine ⟨_, ((ru.add rv).add ((two.mul (Regular.nat 2 (m + 2))).mul t)).add
    ((four.mul (Regular.nat 2 (i.rev.val + 1))).mul q), ?_⟩
  unfold size at *
  linarith only [a, eu, ev, mean_g hg i]

/- Endpoint parity of the two-step reflecting walk. -/

theorem once (x : ℕ) (j : Axis m) : act (Kp (m + 2)) (block (m + 2) x) j =
    (if j.val - 1 < x then (1 : ℝ) else 0)+
    (if j.val + 1 < m + 2 then (if j.val + 1 < x then 1 else 0) else 1 * (if j.val < x then 1 else 0)) := by
  change block (m + 2) x (left j) + (if h : j.val + 1 < m + 2 then block (m + 2) x ⟨j.val + 1, h⟩
      else 1 * block (m + 2) x j) = _
  simp only [block, left]
  by_cases h : j.val + 1 < m + 2
  · rw [dif_pos h, if_pos h]
  rw [dif_neg h, if_neg h]

theorem walk_first (hm : 2 ≤ m) (i : Row m) :
    Modulo 2 1 (walk m (i.val + 1) 0) (if i.val = 1 then 1 else 0) := by
  let v := act (Kp (m + 2)) (block (m + 2) (i.val + 1))
  change Modulo 2 1 (v (left 0) + (if h : 0 + 1 < m + 2 then v ⟨0 + 1, h⟩ else 1 * v 0)) _
  rw [dif_pos (by omega)]
  simp only [v, once, left, Fin.val_zero, if_pos (show 0 + 1 < m + 2 by omega),
    if_pos (show 0 + 1 + 1 < m + 2 by omega)]
  by_cases r : 2 ≤ i.val
  · refine ⟨2, by simpa using Regular.nat 2 2, ?_⟩
    norm_num [show i.val ≠ 1 by omega, show 1 < i.val + 1 by omega, show 2 < i.val + 1 by omega]
  refine ⟨1, Regular.one _, ?_⟩
  rcases (show i.val = 0 ∨ i.val = 1 by omega) with a|a <;> norm_num [a]

theorem walk_last (hm : 2 ≤ m) (i : Row m) :
    Modulo 2 1 (walk m (i.val + 1) (Fin.rev 0)) (if i.rev.val = 1 then 1 else 0) := by
  let v := act (Kp (m + 2)) (block (m + 2) (i.val + 1))
  let j : Axis m := Fin.rev 0
  change Modulo 2 1 (v (left j) + (if h : j.val + 1 < m + 2 then v ⟨j.val + 1, h⟩ else 1 * v j)) _
  have e : j.val = m + 1 := by rw [show j = Fin.rev (0 : Axis m) from rfl, Fin.val_rev, Fin.val_zero]; omega
  rw [dif_neg (by omega)]
  simp only [v, once]
  simp only [left]
  simp only [e, show m + 1 - 1 = m by omega, if_pos (show m + 1 < m + 2 by omega),
    if_neg (show ¬m + 1 + 1 < m + 2 by omega), if_neg (show ¬m + 1 < i.val + 1 by omega), one_mul, add_zero]
  rw [Fin.val_rev]
  by_cases a : i.val = m
  · refine ⟨1, Regular.one _, ?_⟩
    norm_num [a, show m - 1 < m + 1 by omega]
  refine ⟨0, Regular.zero _, ?_⟩
  rw [if_neg (show ¬m < i.val + 1 by omega)]
  by_cases b : m - 1 < i.val + 1
  · norm_num [b, show m + 1 - (i.val + 1) = 1 by omega, show m - i.val = 1 by omega]
  norm_num [b, show m + 1 - (i.val + 1) ≠ 1 by omega, show m - i.val ≠ 1 by omega]

end Fault.Arithmetic.Slice
