import GridFault.Geometry.Transport
import GridFault.Readings

/-!
# A sufficient condition using only the first two drives away from symmetry axes

On horizontal wires `level` is the fraction of the first two squared
currents that comes from AC. Transposition complements this fraction.
Theorem `of_invariant` needs injectivity only away from the middle row.
-/

noncomputable section

/- Normalize by the sum of the first two absolute changes. Their signs are the same. -/
namespace Fault.Grid.Choice
open Region
variable {m : ℕ} {a b x y c d z : ℝ} {e f : Edge m} {p : Port (Node m)}

def size (e : Edge m) := flow (sides m north) e ^ 2 + flow (sides m west) e ^ 2
def point (e : Edge m) (p : Port (Node m)) := (flow p e)^2 / size e
def level (e : Edge m) := point e (sides m west)
def total (m : ℕ) (x y : ℝ) := (x - healthyR (sides m north)) + (y - healthyR (sides m west))
def ratio (m : ℕ) (x y : ℝ) := (y - healthyR (sides m west)) / total m x y
def amount (e : Edge m) (c : ℝ) := gain (selfR e) c * size e

theorem size_pos (e : Edge m) : 0 < size e := by
  obtain ⟨p, h, hp⟩ := first_visible e
  rcases h with rfl|rfl
  · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hp) (sq_nonneg _)
  exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero hp)

theorem nonzero (e : Edge m) (h : Valid c) : amount e c ≠ 0 :=
  mul_ne_zero (gain_ne (self_lt e) h) (size_pos e).ne'

theorem read_point (e : Edge m) (c : ℝ) (p : Port (Node m)) :
    meter e c p = healthyR p + amount e c * point e p := by
  rw [meter, amount, point, mul_assoc, mul_div_cancel₀ _ (size_pos e).ne']

theorem read_total (e : Edge m) (c : ℝ) :
    total m (meter e c (sides m north)) (meter e c (sides m west)) = amount e c := by
  simp only [total, meter, add_sub_cancel_left, amount, size, mul_add]

theorem read_ratio (e : Edge m) (h : Valid c) :
    ratio m (meter e c (sides m north)) (meter e c (sides m west)) = level e := by
  rw [ratio, read_total, read_point e c (sides m west), add_sub_cancel_left,
     mul_div_cancel_left₀ _ (nonzero e h), level]

theorem north_level (e : Edge m) : point e (sides m north) = 1 - level e := by
  rw [eq_sub_iff_add_eq, level, point, point, ← add_div]
  exact div_self (size_pos e).ne'

/- A fixed pair must work on every level. An adaptive third choice needs one pair on each level separately. -/

abbrev Rule (m : ℕ) := ℝ → ℝ → Port (Node m)

def works (rule : Rule m) := ∀ (e f : Edge m) (c d : ℝ), Valid c → Valid d →
    ∀ x y, meter e c (sides m north) = x → meter e c (sides m west) = y →
    meter f d (sides m north) = x → meter f d (sides m west) = y →
    meter e c (rule x y) = meter f d (rule x y) → e = f ∧ c = d

/- The prescribed third pair is exactly the requirement that the same pair separate every level. -/

def last (m : ℕ) := tests m 2

theorem prescription (m : ℕ) : Claim m ↔ works (fun _ _ => last m) := by
  constructor
  · intro h e f c d hc hd x y a b a' b' v
    apply h e f c d (fun i => meter e c (tests m i)) hc hd
    · exact fun _ => (meter_iff hc.1).mpr rfl
    intro i
    apply (meter_iff hd.1).mpr
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl|rfl|rfl
    · exact a'.trans a.symm
    · exact b'.trans b.symm
    exact v.symm
  intro h e f c d r hc hd u v
  have z (i : Fin 3) : meter e c (tests m i) = meter f d (tests m i) :=
    ((meter_iff hc.1).mp (u i)).trans ((meter_iff hd.1).mp (v i)).symm
  exact h e f c d hc hd _ _ (z 0) (z 1) rfl rfl (z 2)

end Fault.Grid.Choice

/- The lower horizontal signature has positive ED current. -/
namespace Fault.Grid

variable {m k i j : ℕ} {g : Field m (m + 1)}

theorem cap_positive {s : ℕ} {F : Field m s} {t : Row s}
    (ht : ∀ i, 0 < F i t) (h : ∀ i j, j < t → 0 ≤ rect false F i j)
    (x y) (hy : y ≤ t) : 0 < F x y := by
  obtain ⟨⟨i, j⟩, hj, lo, st⟩ := first_minimum
    (fun p : Row m × Row s => p.2 ≤ t)
    (fun p => F p.1 p.2) (fun p => s - p.2.val) (x, y) hy
  change j ≤ t at hj
  have le (a b) (hb : b ≤ t) : F i j ≤ F a b := lo (a, b) hb
  by_contra! hn
  have ne := (le x y hy).trans hn
  rcases hj.eq_or_lt with rfl | nz
  · exact (not_lt_of_ge ne) (ht i)
  have n := lt_next_bound nz
  have r := le i (prev j) ((prev_le j).trans hj)
  have a := (line_min (f := fun z => F z j) (i := i) true ne (le _ j hj) (le _ j hj)).1
  have b := h i j nz
  unfold rect at b
  have l : 0 ≤ line false (F i) j := by linarith
  simp only [line, Bool.false_eq_true, false_and, if_false, add_zero] at l
  have z : s - j.val ≤ s - (next j).val := st (i, next j) n (by dsimp; linarith)
  have jt := Fin.lt_def.mp nz
  have bnd : j.val < s := by omega
  have inc : (next j).val = j.val + 1 := by simp [next, bnd]
  omega

theorem Green.bottom_edge (hg : Green g) {t : Axis m} (ht : t.rev = t) (u) :
    bottomPerturb g u t = bottom g u t * (-displacement g t u) := by
  simp only [bottomPerturb, side, bottom, ht, displacement, mul_neg,
    mul_div_cancel₀ _ (hg.top_pos _ _).ne', sub_self, zero_sub]

theorem Green.left_edge (hg : Green g) {t : Axis m} (ht : t.rev = t) (u) :
    leftPerturb g u t = bottom g u t * (1 + displacement g t u) := by
  simp only [leftPerturb, Grid.near, ht, bottom, displacement, mul_add, mul_one,
    mul_div_cancel₀ _ (hg.top_pos _ _).ne', hg.center_eq ht]
  unfold top
  ring

theorem Green.south_positive (hg : Green g) {t : Axis m} (ht : t.rev = t)
    (u) {v} (hv : v < v.rev) : 0 < bottom g u v + bottomPerturb g u v := by
  have vt : v ≤ t := by
    by_contra! h
    have e := Fin.rev_lt_rev.mpr h
    rw [ht] at e
    exact (lt_irrefl _ (h.trans (hv.trans e)))
  refine cap_positive (F := fun i j => bottom g i j + bottomPerturb g i j)
    (t := t) ?_ ?_ u v vt
  · intro i
    dsimp only
    rw [hg.bottom_edge ht]
    have q := mul_pos (hg.bottom_pos i t) (sub_pos.mpr (hg.displacement_range ht i).2)
    linarith
  · intro i j hj
    have e : j < j.rev := hj.trans (by simpa [ht] using Fin.rev_lt_rev.mpr hj)
    rw [rect_add, hg.bottom_lap, hg.extra_lap _ _ (no_zero_rev e)]
    exact add_nonneg (add_nonneg (mass_nonneg ..) (mass_nonneg ..)) (mass_nonneg ..)

end Fault.Grid

/- A boundary comparison on a Dirichlet square controls the whole eastern sector. -/
namespace Fault.Grid

variable {m : ℕ} {g : Field m (m + 1)} {s : Field m m}

/-- Compare a difference on the left with two values on the right. -/
def BoundaryGap (s : Field m m) : Prop :=
  ∀ j : Row m, j.succ < j.succ.rev →
    s 0 (prev j.rev) - s 0 j.rev < s (Fin.last m) j + s (Fin.last m) j.rev

theorem under_ne {j : Row m} (h : j.succ < j.succ.rev) : j.rev ≠ 0 := by
  intro e
  rw [Fin.rev_succ, e, Fin.castSucc_zero] at h
  exact not_lt_of_ge (Fin.zero_le _) h

theorem Kernel.gap (hs : Kernel true s) (b : BoundaryGap s)
    (i) {j : Row m} (hj : j.succ < j.succ.rev) :
    s i (prev j.rev) - s i j.rev < s i.rev j + s i.rev j.rev := by
  have a := b j hj
  rcases (Fin.zero_le i).eq_or_lt with eq | h
  · rw [← eq, Fin.rev_zero]
    exact a
  apply lt_of_mul_lt_mul_right _ (hs.pos 0 j.rev).le
  have c := hs.mirror h j.rev j
  have d := hs.mirror h j.rev j.rev
  rw [Fin.rev_zero] at c d
  linarith only [hs.tp h (prev_lt (under_ne hj)), c, d, mul_lt_mul_of_pos_left a (hs.pos i j.rev)]

theorem before_cast (u : Row m) (h : u ≠ 0) :
    prev u.castSucc = (prev u).castSucc ∧ (prev u).succ = u.castSucc := by
  induction u using Fin.cases with
  | zero => contradiction
  | succ u => simp [← Fin.succ_castSucc]

theorem Green.pulse (hg : Green g) (i) {j : Row m} (hj : j.succ < j.succ.rev) :
    strike g i j.succ.rev = diff (g i) (prev j.rev) - diff (g i) j.rev := by
  have h := hg i j.succ.rev
  change strike g i j.succ.rev + line false (g i) j.succ.rev = _ at h
  simp only [mass, no_zero_rev hj, and_false, if_false] at h
  obtain ⟨e, f⟩ := before_cast j.rev (under_ne hj)
  simp only [Fin.rev_succ, diff, line, Bool.false_eq_true, false_and, if_false,
    add_zero, next_cast, e, f] at h ⊢
  linarith

theorem Green.gap (hg : Green g) (b : BoundaryGap (fun i => diff (g i)))
    (i) {j : Row m} (hj : j.succ < j.succ.rev) :
    side g i.rev j.succ + strike g i j.succ.rev < side g i.rev j.castSucc := by
  rw [hg.pulse i hj]
  have a := hg.dirichlet.gap b i hj
  simp only [side, diff, Fin.rev_castSucc, Fin.rev_succ] at a ⊢
  linarith

theorem Green.pulse_positive (hg : Green g) {t : Axis m} (ht : t.rev = t)
    (i) {j : Axis m} (hj : j < j.rev) : 0 < strike g i j.rev := by
  have jt : j ≤ t := by
    by_contra! h
    have e := Fin.rev_lt_rev.mpr h
    rw [ht] at e
    exact (lt_irrefl _ (h.trans (hj.trans e)))
  apply cap_positive (F := flipY (strike g)) (t := t) _ _ i j jt
  · intro a
    rw [flipY, ht]
    exact hg.strike_pos ht _
  · intro a b hb
    have h : rect false g = mass 0 0 := funext fun x => funext (hg x)
    have e : b < b.rev := hb.trans (by simpa [ht] using Fin.rev_lt_rev.mpr hb)
    rw [rect_flipY, rect_strike, h]
    simp [strike, line, mass, no_zero_rev e]

end Fault.Grid

/- A strict gap at one column suffices to distinguish all the right vertical edges. -/
namespace Fault.Grid

open Region
variable {m : ℕ} {g : Field m (m + 1)} {mid : Axis m}

def raised (g : Field m (m + 1)) (s : Site m) :=
  (Y g s + strike g s.i s.j.rev) / Z g s

theorem Green.east_extra (hg : Green g) (h : mid.rev = mid) (s : Site m) :
    extra (locate east s) = Z g s + (Y g s + strike g s.i s.j.rev) := by
  have a := hg s.i s.j.rev
  change strike g s.i s.j.rev + liftY g s.i s.j.rev = _ at a
  simp only [mass, no_zero_rev s.upper, and_false, if_false] at a
  have b : flow (displaced m) (locate east s) =
      Z g s + (Y g s + strike g s.i s.j.rev) := by
    rw [displaced, locate, hg.EDv]
    simp only [Z, Y, bottom, top, side, Fin.rev_rev]
    linarith only [a]
  rw [extra, b]
  exact abs_of_pos (add_pos (hg.bottom_pos ..) (add_pos (hg.side_pos _ s.upper)
    (hg.pulse_positive h _ s.upper)))

theorem Green.raised_lower (hg : Green g) (h : mid.rev = mid) (s : Site m) :
    coord g s.i.rev s.j < raised g s := by
  rw [raised, coord, bottom_rev]
  exact div_lt_div_of_pos_right (lt_add_of_pos_right _ (hg.pulse_positive h _ s.upper))
    (hg.bottom_pos ..)

theorem Green.raised_upper (hg : Green g) (b : BoundaryGap (fun i => diff (g i)))
    (s : Site m) {j : Axis m} (l : j < s.j) : raised g s < coord g s.i.rev j := by
  obtain ⟨i, v, hv⟩ := s
  change j < v at l
  induction v using Fin.cases with
  | zero => exact (not_lt_of_ge (Fin.zero_le _) l).elim
  | succ v =>
    have a := Fin.castSucc_lt_succ v
    have upper := a.trans (hv.trans (Fin.rev_lt_rev.mpr a))
    have d : bottom g i v.castSucc < bottom g i v.succ :=
      add_lt_add (hg.decreases i (Fin.rev_lt_rev.mpr a))
        (hg.decreases i.rev (Fin.rev_lt_rev.mpr a))
    refine lt_of_lt_of_le (b := coord g i.rev v.castSucc) ?_ ?_
    · simp only [raised, Y, Z, coord, bottom_rev]
      exact (div_lt_div_of_pos_right (hg.gap b i hv) (hg.bottom_pos ..)).trans
        (div_lt_div_of_pos_left (hg.side_pos _ upper) (hg.bottom_pos ..) d)
    · rcases (show j ≤ v.castSucc from Nat.le_of_lt_succ l).eq_or_lt with rfl | jt
      · exact le_rfl
      · exact (hg.coord_y i.rev jt upper).le

theorem Green.row_le (hg : Green g) (h : mid.rev = mid)
    (b : BoundaryGap (fun i => diff (g i))) {s u : Site m}
    (a : coord g s.i s.j = coord g u.i u.j) (c : raised g s = raised g u) :
    s.j ≤ u.j := by
  by_contra! l
  have d := hg.coord_y s.i l s.upper
  have step : s.i < u.i := by
    rcases lt_trichotomy s.i u.i with e | e | e
    · exact e
    · rw [e] at d a
      exact (d.ne a).elim
    · exact ((d.trans (hg.coord_x e u.upper)).ne a).elim
  have x := hg.coord_x (Fin.rev_lt_rev.mpr step) u.upper
  exact ((hg.raised_upper b s l).trans (x.trans (hg.raised_lower h u))).ne c

theorem Green.east_inject (hg : Green g) (h : mid.rev = mid)
    (b : BoundaryGap (fun i => diff (g i))) {s u : Site m} {t : ℝ} (ht : 0 < t)
    (match₁ : MatchShift (locate east s) (locate east u) t) : s = u := by
  simp only [MatchShift, hg.table, pattern, hg.east_extra h] at match₁
  obtain ⟨a, c, d⟩ := match₁
  have eq : Y g s + strike g s.i s.j.rev = t * (Y g u + strike g u.i u.j.rev) := by
    linarith only [d, c]
  have q : raised g s = raised g u := by
    rw [raised, raised, eq, c, mul_div_mul_left _ _ ht.ne']
  have z : coord g s.i s.j = coord g u.i u.j := by
    change X g s / Z g s = X g u / Z g u
    rw [a, c, mul_div_mul_left _ _ ht.ne']
  have j := le_antisymm (hg.row_le h b z q) (hg.row_le h b z.symm q.symm)
  have i : s.i = u.i := by
    rw [j] at z
    rcases lt_trichotomy s.i u.i with e | e | e
    · exact ((hg.coord_x e u.upper).ne z.symm).elim
    · exact e
    · exact ((hg.coord_x e u.upper).ne z).elim
  cases s
  cases u
  exact (Site.mk.injEq ..).mpr ⟨i, j⟩

end Fault.Grid

/- Transposition preserves the unordered first pair, but cannot create a collision. -/
namespace Fault.Grid.Choice
open Region
variable {m : ℕ} {a b x y c d z : ℝ} {e f : Edge m} {p : Port (Node m)}

abbrev place : Edge m → Slot m
  | .inl s | .inr s => s

def aligns (e f : Edge m) (t : ℝ) :=
  magnitude e north = t * magnitude f north ∧
  magnitude e west = t * magnitude f west ∧
  |flow (last m) e| = t * |flow (last m) f|

private theorem south_lt (s : Site m) :
    |flow (last m) (locate south s)| < |flow (last m) (locate east s)| := by
  obtain ⟨g, hg⟩ := green_exists m
  have a : 0 < X g s := hg.side_pos _ s.upper
  have b : 0 < Y g s := hg.side_pos _ s.upper
  have c : 0 < Z g s := hg.bottom_pos ..
  by_cases parity : (m + 2) % 2 = 0
  · have eq : last m = sides m east := by simp [last, tests, triple, parity, sides]
    rw [eq]
    change magnitude _ east < magnitude _ east
    rw [hg.table, hg.table]
    simp only [pattern]
    linarith
  let t : Axis m := ⟨(m + 2) / 2, by omega⟩
  have mid : t.rev = t := by apply Fin.ext; rw [Fin.val_rev]; dsimp [t]; omega
  have hp := hg.pulse_positive mid s.i s.upper
  have h : flow (displaced m) (locate south s) =
      Z g s + (Y g s - strike g s.i s.j.rev) := by
    rw [locate, displaced, hg.ED]
    simp only [Z, Y, bottom, top, side, Fin.rev_rev]
    ring
  have eq : last m = displaced m := by simp [last, tests, triple, show m % 2 ≠ 0 by omega, displaced]
  rw [eq, h]
  change _ < extra (locate east s)
  rw [hg.east_extra mid s]
  exact abs_lt.mpr ⟨by linarith, by linarith⟩

theorem transpose_impossible (i : Row m) (j : Axis m) (h : j ≠ j.rev) {t : ℝ}
    (ht : 0 < t) : ¬ aligns (.inl (i, j)) (.inr (i, j)) t := by
  intro v
  obtain ⟨g, hg⟩ := green_exists m
  rcases lt_or_gt_of_ne h with r|r
  · let s : Site m := ⟨i, j, r⟩
    change aligns (locate north s) (locate west s) t at v
    have a : 0 < Y g s := hg.side_pos _ s.upper
    have b : 0 < Z g s := hg.bottom_pos ..
    simp only [aligns, hg.table, pattern] at v
    linarith only [v.1, v.2.1, a, b, mul_pos ht a, mul_pos ht b]
  let s : Site m := ⟨i, j.rev, by simpa⟩
  have u : aligns (locate south s) (locate east s) t := by simpa [s, locate] using v
  have a : 0 < X g s := hg.side_pos _ s.upper
  have b : 0 < Z g s := hg.bottom_pos ..
  simp only [aligns, hg.table, pattern] at u
  have ht' : t = 1 := by
    apply mul_right_cancel₀ (add_pos a b).ne'
    linarith only [u.1, u.2.1]
  rw [ht', one_mul, one_mul, one_mul] at u
  exact (south_lt s).ne u.2.2

/- A stronger, single scalar separation test on horizontal edges suffices. -/

/-- The transpose-invariant quantity J in the scalar criterion. -/
def invariant (s : Slot m) :=
  level (.inl s) * (1 - level (.inl s))

theorem fold (e : Edge m) :
    invariant (place e) = level e * (1 - level e) := by
  rcases e with s|⟨i, j⟩
  · rfl
  have h : level (m := m) (.inr (i, j)) = 1 - level (.inl (i, j)) := by
    rw [← north_level]
    unfold level point size
    rw [flow_transpose, flow_transpose]
    change (flow (sides m north) (.inl (i, j)))^2 /
        ((flow (sides m west) (.inl (i, j)))^2 + (flow (sides m north) (.inl (i, j)))^2) = _
    rw [add_comm (_ : ℝ)]
  rw [h, sub_sub_cancel, mul_comm]
  rfl

theorem same_place (hf : offAxis e) (he : place e = place f)
    {t : ℝ} (ht : 0 < t) (a : aligns e f t) : e = f := by
  rcases e with ⟨i, j⟩|⟨i, j⟩ <;> rcases f with s|s <;>
    change (i, j) = s at he <;> subst s
  · rfl
  · exact (transpose_impossible i j hf ht a).elim
  · apply (transpose_impossible i j hf (inv_pos.mpr ht) _).elim
    obtain ⟨x, y, z⟩ := a
    simp only [aligns, x, y, z, inv_mul_cancel_left₀ ht.ne', and_self]
  rfl

theorem of_two (h : ∀ e f : Edge m, offAxis e → offAxis f → level e = level f →
    place e = place f) : Claim m := by
  apply (prescription m).mpr
  intro e f c d hc hd x y a b a' b' v
  have u := a.trans a'.symm
  have w := b.trans b'.symm
  obtain ⟨t, ht, same, k⟩ := shared_factor hc hd u w
  suffices e = f from ⟨this, same this⟩
  have ki : aligns e f t := ⟨k _ u, k _ w, k _ v⟩
  have le := read_ratio e hc
  have lf := read_ratio f hd
  rw [u, w] at le
  by_cases he : offAxis e
  · have hf : offAxis f := by
      by_contra q
      apply (show ¬offAxis e from (detects_axis e hc).mp (by
        rw [u, w]
        exact (detects_axis f hd).mpr q))
      exact he
    exact same_place he (h e f he hf (le.symm.trans lf)) ht ki
  have ho : (m + 2) % 2 ≠ 0 := fun q => he (even_off q e)
  have eq : last m = displaced m := by simp [last, tests, triple, show m % 2 ≠ 0 by omega, displaced]
  unfold aligns at ki
  rw [eq] at ki
  exact axis_unique ht ki he

theorem of_invariant (h : ∀ i j : Slot m, i.2 ≠ i.2.rev → j.2 ≠ j.2.rev →
    invariant i = invariant j → i = j) : Claim m := by
  apply of_two
  intro e f he hf a
  apply h
  · cases e <;> exact he
  · cases f <;> exact hf
  rw [fold, fold, a]

end Fault.Grid.Choice
