import GridFault.Parity.Signals

/-!
# Horizontal order, strict decrease and corner exclusion
-/

noncomputable section

/- The side current itself has strictly positive minors above its nodal line. -/
namespace Fault.Grid.Panel
open Rim

variable {m n k : ℕ}

noncomputable section
variable {g : Field m (m + 1)} {i r : Row m} {j l t : Axis m}

theorem side_minor_all (hg : Green g) (ik : i < r) (jl : j < l)
    (lt : l < l.rev) : side g r j * side g i l < side g i j * side g r l := by
  let f := side g
  let bnd : Axis m := ⟨m / 2, by omega⟩
  have a (y : Axis m) (h : y ≤ bnd) : y < y.rev := by
    rw [Fin.le_def] at h
    rw [Fin.lt_def, Fin.val_rev]
    dsimp [bnd] at h
    omega
  have lb : l ≤ bnd := by
    rw [Fin.lt_def, Fin.val_rev] at lt
    rw [Fin.le_def]
    dsimp [bnd]
    omega
  have eq (x y) (h : y ≤ bnd) : rect false f x y = mass 0 0 x y := by
    rw [hg.side_lap]
    simp [mass, no_zero_rev (a y h)]
  have e (x b c d) (xb : x < b) (cd : c < d) (dt : d ≤ bnd) :
      box false (wedge f f) x b c d = mass 0 0 x c * f b d := by
    have h₁ := ne_of_lt (lt_of_le_of_lt (Fin.zero_le x) xb)
    have h₂ := ne_of_lt (lt_of_le_of_lt (Fin.zero_le c) cd)
    have ct := cd.le.trans dt
    rw [box_wedge, eq _ _ ct, eq _ _ dt, eq _ _ ct, eq _ _ dt]
    simp [mass, h₁, h₂]
  apply sub_pos.mp
  apply box_pos false (wedge f f) true bnd _ _ _ _ _ i r j l ik (fun _ => jl)
    lb
  · intro x y z
    right; right
    have q : next bnd = bnd.rev ∨ (next bnd).rev = next bnd := by
      simp only [Fin.ext_iff, Fin.val_rev, right_val, bnd]
      split <;> omega
    rcases q with h|h
    · right
      simp only [wedge, f, h, side_rev]
      ring
    · left
      simp [wedge, f, side, h]
  · intros; simp [wedge]
  · intros; simp [wedge, mul_comm]
  · intro x b c d xb cd dt
    rw [e _ _ _ _ xb (cd rfl) dt]
    exact mul_nonneg (mass_nonneg ..) (hg.side_pos _ (a _ dt)).le
  · intro b d xb cd dt
    rw [e _ _ _ _ xb (cd rfl) dt]
    exact mul_pos (by simp [mass]) (hg.side_pos _ (a _ dt))

theorem side_minor (hg : Green g) (ht : t.rev = t) (ik : i < r) (jl : j < l)
    (lt : l < t) : side g r j * side g i l < side g i j * side g r l :=
  side_minor_all hg ik jl (lt.trans (by simpa [ht] using Fin.rev_lt_rev.mpr lt))

theorem ratio_rise (hg : Green g) (ht : t.rev = t) (x : i < i.rev)
    (v : l < l.rev) (y : j ≤ l) {c : ℝ}
    (a : c * side g i j < side g i.rev j) :
    c * side g i l < side g i.rev l := by
  rcases y.eq_or_lt with rfl|y
  · exact a
  have lt : l < t := by
    by_contra! q
    have z := Fin.rev_le_rev.mpr q
    rw [ht] at z
    exact (not_le.mpr v) (z.trans q)
  have d := hg.side_pos i (y.trans (v.trans (Fin.rev_lt_rev.mpr y)))
  apply lt_of_mul_lt_mul_left _ d.le
  rw [mul_left_comm, ← mul_assoc]
  exact (mul_lt_mul_of_pos_right a (hg.side_pos i v)).trans (side_minor hg ht x y lt)

end
end Fault.Grid.Panel

/- On either side of the middle cut the second and third currents
order both indices. The ratios at equal depths separate all cuts. -/
namespace Fault.Grid

open Region

variable {m : ℕ} {f : Field m (m + 1)}
  {i k : Row m} {j l : Axis m} {s u : Site m} {t : ℝ}

def tilt (f : Field m (m + 1)) (i j) := side f i j / side f i.rev j

theorem Green.tilt_x (g : Green f) (ik : i < k) (hj : j < j.rev) :
    tilt f k j < tilt f i j := by
  have d (a) : 0 < coord f a j := div_pos (g.side_pos _ hj) (g.bottom_pos ..)
  have e (a) : coord f a j / coord f a.rev j = tilt f a j := by
    rw [coord, coord, bottom_rev, div_div_div_cancel_right₀ (g.bottom_pos ..).ne']
    rfl
  rw [← e, ← e]
  apply (div_lt_div_iff₀ (d _) (d _)).mpr
  exact mul_lt_mul_of_pos_right (g.coord_x ik hj) (d _) |>.trans
    (mul_lt_mul_of_pos_left (g.coord_x (Fin.rev_lt_rev.mpr ik) hj) (d _))

theorem Green.tilt_y (g : Green f) (hi : i < i.rev) (jl : j < l) (hl : l < l.rev) :
    tilt f i l < tilt f i j := by
  have hj := jl.trans (hl.trans (Fin.rev_lt_rev.mpr jl))
  apply (div_lt_div_iff₀ (g.side_pos i.rev hl) (g.side_pos i.rev hj)).mpr
  rw [mul_comm]
  exact Panel.side_minor_all g hi jl hl

theorem Green.side_gt (g : Green f) (hj : j < j.rev) :
    side f i.rev j < side f i j ↔ i < i.rev := by
  have h (a : Row m) : a < a.rev ↔ coord f a.rev j < coord f a j := by
    refine ⟨fun e => g.coord_x e hj, fun e => ?_⟩
    rcases lt_trichotomy a a.rev with x|x|x
    · exact x
    · exact (e.ne (congrArg (fun b => coord f b j) x.symm)).elim
    · exact (not_lt.mpr (g.coord_x x hj).le e).elim
  rw [h i, coord, coord, bottom_rev, div_lt_div_iff_of_pos_right (g.bottom_pos ..)]

theorem Green.tilt_order (g : Green f) (hj : j < j.rev) (hl : l < l.rev)
    (jl : j < l) (ht : 0 < t) (a : side f i l = t * side f k j)
    (b : side f i.rev l = t * side f k.rev j) (x : i < i.rev) :
    i < k ∧ k < k.rev := by
  have h := (g.side_gt hl).mpr x
  rw [a, b] at h
  have y := (g.side_gt hj).mp (lt_of_mul_lt_mul_left h ht.le)
  refine ⟨?_, y⟩
  have e : tilt f i l = tilt f k j := by
    rw [tilt, tilt, a, b, mul_div_mul_left _ _ ht.ne']
  have d := g.tilt_y x jl hl
  rw [e] at d
  rcases lt_trichotomy i k with z|rfl|z
  · exact z
  · exact (lt_irrefl _ d).elim
  · exact (not_lt.mpr (g.tilt_x z hj).le d).elim

theorem Green.depth (g : Green f) (hj : j < j.rev) (hl : l < l.rev)
    (a : coord f i j < coord f k l) (b : coord f i.rev j < coord f k.rev l) :
    l < j := by
  by_contra! h
  have e (x y : Row m) (p : x ≤ y) : coord f y l ≤ coord f x j := by
    refine le_trans (b := coord f y j) ?_ ?_
    · rcases h.eq_or_lt with rfl|z
      · exact le_rfl
      · exact (g.coord_y y z hl).le
    · rcases p.eq_or_lt with rfl|z
      · exact le_rfl
      · exact (g.coord_x z hj).le
  rcases le_total i k with p|p
  · exact (not_le.mpr a) (e _ _ p)
  · exact (not_le.mpr b) (e _ _ (Fin.rev_le_rev.mpr p))

def AlongOrder (s u : Site m) :=
  u.j < s.j ∧
    (s.i < u.i ∧ u.i < u.i.rev ∨
     s.i.rev < u.i.rev ∧ u.i.rev < u.i ∨
     s.i = s.i.rev ∧ u.i = u.i.rev)

theorem Green.along_order (g : Green f) (ht : 0 < t)
    (e : Match3 (locate south s) (locate north u) t) : AlongOrder s u := by
  simp only [Match3, g.table, pattern, X, Y, Z] at e
  obtain ⟨z, x, y⟩ := e
  have v : t * bottom f u.i u.j < bottom f s.i s.j := by
    rw [z]
    apply mul_lt_mul_of_pos_left _ ht
    linarith only [g.side_pos u.i u.upper, g.side_pos u.i.rev u.upper]
  have q (w a : ℝ) (ha : 0 < a) (h : w = t * a) :
      w / bottom f s.i s.j < a / bottom f u.i u.j := by
    apply (div_lt_div_iff₀ (g.bottom_pos ..) (g.bottom_pos ..)).mpr
    rw [h, mul_comm t, mul_assoc]
    exact mul_lt_mul_of_pos_left v ha
  have d := g.depth (i := s.i) (k := u.i) s.upper u.upper
    (q _ _ (g.side_pos _ u.upper) x) (by
      rw [coord, coord, bottom_rev, bottom_rev]
      exact q _ _ (g.side_pos _ u.upper) y)
  refine ⟨d, ?_⟩
  rcases lt_trichotomy s.i s.i.rev with p|p|p
  · exact .inl (g.tilt_order u.upper s.upper d ht x y p)
  · have h := (mul_left_cancel₀ ht.ne' (x.symm.trans (by rwa [p] : side f s.i s.j =
        t * side f u.i.rev u.j)))
    refine Or.inr (Or.inr ⟨p, ?_⟩)
    rcases lt_trichotomy u.i u.i.rev with a|a|a
    · exact ((g.side_gt u.upper |>.mpr a).ne h.symm).elim
    · exact a
    · have b := (g.side_gt (i := u.i.rev) u.upper).mpr (by simpa using a)
      rw [Fin.rev_rev] at b
      exact (b.ne h).elim
  · have h := g.tilt_order (i := s.i.rev) (k := u.i.rev) u.upper s.upper d ht y
      (by simpa using x) (by simpa using p)
    rw [Fin.rev_rev] at h
    exact .inr (.inl h)

end Fault.Grid

/- Reflect two cuts about their midpoint. The value at the cut farther
from the source is strictly smaller when that midpoint is on the right. -/
namespace Fault.Grid
open Rim Region

variable {m : ℕ} {f : Field m (m + 1)} {s u : Site m} {t : ℝ}

theorem Green.far_drop (g : Green f) {x z : Row m} (xz : x < z) (hx : x.rev ≤ z)
    {y : Axis m} (hy : y < y.rev) : side f z y < side f x y := by
  by_contra! hn
  let v := side f
  let P (q : Row m × Row m × Axis m) :=
    q.1 < q.2.1 ∧ q.1.rev ≤ q.2.1 ∧ q.2.2 < q.2.2.rev
  obtain ⟨⟨i, k, j⟩, ⟨ik, ir, hj⟩, lo, st⟩ := first_minimum P
    (fun p => v p.1 p.2.2 - v p.2.1 p.2.2)
    (fun p => p.1.val) (x, z, y) ⟨xz, hx, hy⟩
  change i < k at ik
  change i.rev ≤ k at ir
  change j < j.rev at hj
  have h : v i j - v k j ≤ 0 :=
    (lo (x, z, y) ⟨xz, hx, hy⟩).trans (sub_nonpos.mpr hn)
  have iu : i.rev < k := by
    rcases ir.eq_or_lt with rfl|p
    · exact (not_le.mpr ((g.side_gt hj).mpr ik) (sub_nonpos.mp h)).elim
    · exact p
  have ni : i ≠ 0 := by
    intro b
    rw [b, Fin.rev_zero] at iu
    exact not_lt.mpr (Fin.le_last _) iu
  have nk : k ≠ 0 := ne_of_gt ((Fin.zero_le i).trans_lt ik)
  have li := (ik.trans_le (Fin.le_last _)).ne
  have dn : v i j - v k j ≤ v i (prev j) - v k (prev j) :=
    lo (i, k, prev j) ⟨ik, ir, (prev_le j).trans_lt (hj.trans_le (Fin.rev_le_rev.mpr (prev_le j)))⟩
  have up : v i j - v k j ≤ v i (next j) - v k (next j) := by
    have a : next j < (next j).rev ∨ (next j).rev = next j ∨ next j = j.rev := by
      rw [Fin.lt_def, Fin.val_rev] at hj
      simp only [Fin.lt_def, Fin.ext_iff, Fin.val_rev, right_val]
      split <;> omega
    rcases a with a|a|a
    · exact lo (i, k, next j) ⟨ik, ir, a⟩
    · simpa [v, side, a] using h
    · change _ ≤ side f i (next j) - side f k (next j)
      rw [a, side_rev, side_rev]
      change _ ≤ -v i j - -v k j
      linarith
  have rt : v i j - v k j ≤ v (next i) j - v (prev k) j := by
    have a : (next i).rev ≤ prev k := by
      rw [rev_next]
      simp only [Fin.le_def, left_val]
      exact Nat.sub_le_sub_right ir _
    rcases lt_trichotomy (next i) (prev k) with e|e|e
    · exact lo (next i, prev k, j) ⟨e, a, hj⟩
    · rw [e, sub_self]
      exact h
    · have w : next i = k ∧ prev k = i := by
        rw [Fin.lt_def, left_val, right_val] at e
        rw [Fin.lt_def] at ik
        simp only [Fin.ext_iff, right_val, left_val]
        split_ifs at * <;> omega
      rw [w.1, w.2]
      linarith
  have eq (a : Row m) (ha : a ≠ 0) : rect false v a j = 0 := by
    rw [g.side_lap]
    simp [mass, ha.symm]
  have e := eq i ni
  have d := eq k nk
  simp only [rect, line, Bool.false_eq_true, true_and, ni, nk, li, false_and, if_false, add_zero] at e d
  by_cases kl : k = Fin.last m
  · rw [if_pos kl, show next k = k by rw [kl, next_last]] at d
    have p : 0 < v (prev i) j := g.side_pos _ hj
    linarith only [e, d, rt, up, dn, h, p]
  · rw [if_neg kl] at d
    have a : P (prev i, next k, j) := by
      refine ⟨(prev_le i).trans_lt (ik.trans_le (le_next k)), ?_, hj⟩
      change (prev i).rev ≤ next k
      rw [rev_prev]
      exact (lt_next_bound iu).trans (le_next k)
    have b : v (prev i) j - v (next k) j ≤ v i j - v k j := by
      linarith only [e, d, rt, up, dn]
    exact (not_le.mpr (prev_lt ni)) (st (prev i, next k, j) a b)

theorem Green.along_small (g : Green f) (ht : 0 < t)
    (e : Match3 (locate south s) (locate north u) t) : t < 1 := by
  obtain ⟨d, p⟩ := g.along_order ht e
  simp only [Match3, g.table, pattern, X, Y, Z] at e
  have a (x : Row m) : side f x s.j < side f x u.j :=
    sub_lt_sub (g.decreases x d) (g.decreases x (Fin.rev_lt_rev.mpr d))
  have b {x y : Row m} (h : side f x s.j = t * side f y u.j)
      (k : side f x s.j < side f y u.j) : t < 1 := by
    rw [h] at k
    exact lt_of_mul_lt_mul_right (k.trans_eq (one_mul _).symm) (g.side_pos y u.upper).le
  rcases p with ⟨ik, kr⟩|⟨ik, kr⟩|⟨ix, ky⟩
  · apply b e.2.2
    exact (a _).trans (g.far_drop (Fin.rev_lt_rev.mpr ik)
      (by rw [Fin.rev_rev]; exact (kr.trans (Fin.rev_lt_rev.mpr ik)).le) u.upper)
  · apply b e.2.1
    have k := Fin.rev_lt_rev.mpr ik
    rw [Fin.rev_rev, Fin.rev_rev] at k
    exact (a _).trans (g.far_drop k (kr.trans k).le u.upper)
  · have b₁ : s.i = u.i := by
      simp only [Fin.ext_iff, Fin.val_rev] at ix ky ⊢
      omega
    apply b e.2.1
    rw [b₁]
    exact a _

end Fault.Grid

/- The balance at a corner leaves a gap of more than two in the ratio
of the side currents, as soon as the cut moves away from that corner. -/
namespace Fault.Grid
open Rim

variable {m : ℕ} {f : Field m (m + 1)}
  {i k : Row m} {j : Axis m}

theorem upper_start (m : ℕ) : (0 : Axis m) < (0 : Axis m).rev := by
  rw [Fin.rev_zero]
  exact Nat.succ_pos _

theorem Green.corner_flux (g : Green f) :
    bottom f 0 0 = side f (0 : Row m).rev 0 ∧
      side f 0 0 + side f (0 : Row m).rev 0 = 1 / 2 := by
  have flux (p : Port (Node m)) : flow p (.inl (0, 0)) + flow p (.inr (0, 0)) =
      supply p (A m) 1 := by
    have e := (balance _ _).mp (unit_spec p) (0, 0)
    simp only [lap, prev_zero, next_first, sub_self, zero_add] at e
    exact e
  have u : top f 0 0 + side f 0 0 = 1 := by
    have q := flux (A m, B m)
    rw [flow_transpose, g.AB, show (A m).swap = A m from rfl,
      show (B m).swap = C m from rfl, g.AC] at q
    simpa [supply, A, B] using q
  have w : bottom f 0 0 + -side f (0 : Row m).rev 0 = 0 := by
    have q := flux (C m, D m)
    rw [flow_transpose, g.CD, show (C m).swap = B m from rfl,
      show (D m).swap = D m from rfl, g.BD] at q
    simpa [supply, A, C, D] using q
  exact ⟨by linarith, by linarith only [linear_identity f 0 0, u, w]⟩

theorem Green.tilt_le (g : Green f) (ik : i ≤ k) (h : i ≤ i.rev) (hj : j < j.rev) :
    tilt f k j ≤ tilt f i 0 := by
  refine le_trans (b := tilt f i j) ?_ ?_
  · rcases ik.eq_or_lt with rfl|p
    · exact le_rfl
    · exact (g.tilt_x p hj).le
  rcases (Fin.zero_le j).eq_or_lt with p|p
  · rw [← p]
  rcases h.eq_or_lt with q|q
  · simp only [tilt, ← q, div_self (g.side_pos i hj).ne',
      div_self (g.side_pos i (upper_start _)).ne', le_refl]
  · exact (g.tilt_y q p hj).le

theorem Green.tilt_gap (g : Green f) (hm : 2 ≤ m) (hi : 0 < i) (hj : j < j.rev) :
    tilt f i j + 2 < tilt f 0 0 := by
  let a := next (0 : Row m)
  have av : a.val = 1 := by rw [show a = next (0 : Row m) from rfl, right_val]; simp; omega
  have ar : a ≤ a.rev := by rw [Fin.le_def, Fin.val_rev]; omega
  have gt : a.rev < (0 : Row m).rev := Fin.rev_lt_rev.mpr
    (show (0 : Row m) < a by rw [Fin.lt_def, Fin.val_zero]; omega)
  have r := upper_start m
  have h := g.far_drop gt (by rw [Fin.rev_rev, Fin.rev_zero]; exact Fin.le_last _) r
  have e := g.side_lap 0 0
  have n : (0 : Row m) ≠ Fin.last m := by simp; omega
  simp only [rect, line, prev_zero, Bool.false_eq_true, false_and, true_and, n,
    if_true, if_false, mass, no_zero_rev r, and_true, true_and] at e
  have q : next (0 : Axis m) < (next (0 : Axis m)).rev := by
    rw [Fin.lt_def, Fin.val_rev, right_val]
    simp
    omega
  have b : side f a 0 + 2 * side f (0 : Row m).rev 0 < side f 0 0 := by
    unfold a
    linarith only [e, g.corner_flux.2, g.side_pos 0 q]
  have k := g.tilt_le (lt_next_bound hi) ar hj
  refine (add_le_add_right k 2).trans_lt ?_
  have p := div_lt_div_of_pos_left (g.side_pos a r) (g.side_pos _ r) h
  refine (add_lt_add_right p 2).trans ?_
  have d := g.side_pos (0 : Row m).rev r
  rw [tilt, lt_div_iff₀ d, add_mul, div_mul_cancel₀ _ d.ne']
  exact b

end Fault.Grid

/- No wire meeting any corner belongs to an ambiguous pair of the
prescribed even probes. The argument here uses only current balances. -/
namespace Fault.Grid
open Region

variable {m : ℕ} {f : Field m (m + 1)} {s u : Site m} {t : ℝ}

def EndSite (s : Site m) := s.j = 0 ∧ (s.i = 0 ∨ s.i.rev = 0)

theorem Green.end_ratio (g : Green f) (h : EndSite u) :
    (Z f u + X f u + Y f u) / Z f u = tilt f 0 0 + 2 := by
  have d := g.side_pos (0 : Row m).rev (upper_start m)
  obtain ⟨y, p⟩ := h
  simp only [X, Y, Z, y, tilt]
  rcases p with a|a
  · rw [a, g.corner_flux.1]
    rw [add_div, add_div, div_self d.ne']
    ring
  · have b := congrArg Fin.rev a
    rw [Fin.rev_rev] at b
    rw [a, b, bottom_rev, g.corner_flux.1]
    rw [add_div, add_div, div_self d.ne']
    ring

theorem Green.across_ends (g : Green f) (hm : 2 ≤ m) (ht : 0 < t)
    {i : Row m} {j : Axis m} (hj : j < j.rev)
    (a : bottom f i j = t * X f u)
    (b : side f i j = t * (Z f u + X f u + Y f u))
    (c : side f i.rev j = t * Z f u) :
    i < i.rev ∧ ¬EndSite u ∧ ¬(j = 0 ∧ (i = 0 ∨ i.rev = 0)) := by
  have l : i < i.rev := by
    apply (g.side_gt hj).mp
    rw [b, c]
    apply mul_lt_mul_of_pos_left _ ht
    linarith only [g.sum_pos u]
  have e : tilt f i j = (Z f u + X f u + Y f u) / Z f u := by
    rw [tilt, b, c, mul_div_mul_left _ _ ht.ne']
  have w : ¬EndSite u := by
    intro h
    rw [g.end_ratio h] at e
    linarith only [e, g.tilt_le (Fin.zero_le i) (Fin.zero_le _) hj]
  refine ⟨l, w, ?_⟩
  rintro ⟨rfl, p⟩
  have k : i = 0 := p.resolve_right (ne_of_gt ((Fin.zero_le i).trans_lt l))
  subst i
  rw [g.corner_flux.1] at a
  have q := mul_left_cancel₀ ht.ne' (a.symm.trans c)
  have y : 0 < u.i.rev := by
    rcases (Fin.zero_le u.i.rev).eq_or_lt with h|h
    · have x : u.i = (0 : Row m).rev := by
        rw [h, Fin.rev_rev]
      have z : coord f u.i 0 = 1 := by
        rw [coord, x, bottom_rev, g.corner_flux.1,
          div_self (g.side_pos _ (upper_start _)).ne']
      have z' : coord f u.i u.j = 1 := by
        change X f u / Z f u = 1
        rw [q]
        exact div_self (g.bottom_pos _ _).ne'
      rcases (Fin.zero_le u.j).eq_or_lt with p|p
      · exact (w ⟨p.symm, Or.inr h.symm⟩).elim
      · exact ((g.coord_y u.i p u.upper).ne (z'.trans z.symm)).elim
    · exact h
  have h := g.tilt_gap hm y u.upper
  have z : tilt f u.i.rev u.j = Y f u / Z f u := by
    rw [tilt, Fin.rev_rev]
    exact congrArg (fun a => Y f u / a) q
  rw [z, e, q] at h
  have p : 0 < Z f u := g.bottom_pos _ _
  rw [add_div, add_div, div_self p.ne'] at h
  linarith

theorem AlongOrder.no_ends (e : AlongOrder s u) (hm : 2 ≤ m) : ¬EndSite s ∧ ¬EndSite u := by
  constructor
  · exact fun h => (ne_of_gt ((Fin.zero_le u.j).trans_lt e.1)) h.1
  · rintro ⟨_, a⟩
    obtain ⟨_, w⟩ := e
    simp only [Fin.ext_iff, Fin.val_rev, Fin.val_zero, Fin.lt_def] at a w
    omega

theorem Green.avoid_ends (g : Green f) (hm : 2 ≤ m) {r : Region} (hr : r ≠ south)
    (ht : 0 < t) (e : Match3 (locate south s) (locate r u) t) : ¬EndSite s ∧ ¬EndSite u := by
  cases r with
  | south => exact (hr rfl).elim
  | north => exact (g.along_order ht e).no_ends hm
  | west =>
    simp only [Match3, g.table, pattern, X, Y, Z] at e
    have a := g.across_ends (u := u) hm ht s.upper e.1 e.2.1 e.2.2
    exact ⟨a.2.2, a.2.1⟩
  | east =>
    simp only [Match3, g.table, pattern, X, Y, Z] at e
    have a := g.across_ends (u := u) (i := s.i.rev) hm ht s.upper
      (by rw [bottom_rev]; exact e.1) e.2.2 (by rw [Fin.rev_rev]; exact e.2.1)
    rw [Fin.rev_rev] at a
    exact ⟨fun h => a.2.2 ⟨h.1, h.2.symm⟩, a.2.1⟩

end Fault.Grid
