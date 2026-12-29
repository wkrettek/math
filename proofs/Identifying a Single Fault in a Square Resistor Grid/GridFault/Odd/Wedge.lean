import GridFault.Odd.Frequencies
import GridFault.Odd.Rim

/-!
# Excluding the corner and near-axis pairs
-/

noncomputable section

/- At a cut far from the top and bottom boundaries, the signals are actual scaled circuit currents. -/
namespace Fault.Arithmetic.Slice
open Q2 hiding B C

open Grid
variable {m : ℕ}

variable {g : Field m (m + 1)} {i : Row m} {j : Axis m}

def Lit (e : Edge m) :=
  ∃ t : ℝ, t ≠ 0 ∧ Bright (t * flow (A m, B m) e) (t * flow (A m, C m) e) (t * flow (E m, D m) e)

theorem farther (hg : Green g) (p : Filter m)
    (h : i.val + 2 < j.val) (r : i.val + 1 < j.rev.val) :
    let t := zig (i.val + 1) m
    let h₀ := observe j (t * (halfKey m)^2 * p.mass)
    let h₁ := observe j (t * (halfKey m)^2 * p.l)
    let h₂ := observe j.rev (t * (halfKey m)^2 * p.l)
    let h₃ := observe j.rev (t * (halfKey m)^2 * p.mass)
    let h₄ := observe j (t * (halfKey m)^3 * p.mass)
    size m * flow (A m, B m) (.inl (i, j)) = (h₀ + h₂) / 2 ∧
    size m * flow (A m, C m) (.inl (i, j)) = (h₀ - h₃) / 2 ∧
    size m * flow (E m, D m) (.inl (i, j)) = (3 * h₀ + h₁) / 2 - h₄ ∧
    size m * flow (E m, D m) (.inr (i, j)) = h₄ - (h₀ - h₁) / 2 := by
  have u := read_front hg p (show i.val + 1 < j.val by omega)
  have v := read_front hg p r
  have w := read_rear hg p i j
  have x := read_rear hg p i j.rev
  rw [Fin.rev_rev] at x
  have y := read_loop hg p (show i.val + 1 + 1 < j.val from h)
  rw [loop] at y
  have z := hg i j
  have j₀ : (0 : Axis m) ≠ j := by intro e; rw [← e, Fin.val_zero] at h; omega
  simp only [rect, mass, j₀, and_false, if_false] at z
  dsimp only
  rw [hg.AB, hg.AC, hg.ED, hg.EDv, top, side, strike, liftY]
  have zz := congrArg (fun t => size m * t) z
  dsimp only at zz
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith only [u, v, w, x, y, zz]

theorem zig_scale {x d : ℕ} {b : Mat m} (e : P (edge (halfKey m)) x = d * b)
    (v : Mat m →ₗ[ℝ] ℝ) (w : Mat m) (k : ℕ) :
    v (zig x m * (halfKey m)^k * w) =
      ((-1 : ℝ)^x * d) * v (b * (halfKey m)^k * w) := by
  have a : cs (K := spine m) ((-1 : ℝ)^x * d) = (-1 : Mat m)^x * d := by
    simp only [cs, map_mul, map_pow, map_neg, map_one, map_natCast]
  rw [zig, e, show (-1 : Mat m)^x * (d * b) * (halfKey m)^k * w =
    ((-1 : Mat m)^x * d) * (b * (halfKey m)^k * w) by ring, ← a, cs, ← Algebra.smul_def,
    map_smul, smul_eq_mul]

end Fault.Arithmetic.Slice

/- The odd parity holds simultaneously for both orientations in a central wedge. -/
namespace Fault.Arithmetic.Slice
open Q2 hiding B C

open Grid
variable {m : ℕ}

theorem Bright.swap {r s t : ℝ} (h : Bright r s t) : Bright s r t :=
  ⟨h.2.1, h.1, h.2.2.1, add_comm r s ▸ h.2.2.2⟩

theorem wedge {g : Field m (m + 1)} (hg : Green g) (ho : (m + 2) % 2 = 1) {i : Row m} {j : Axis m}
    (h : i.val + 3 < j.val) (r : i.val + 2 < j.rev.val) (b : 3 < j.rev.val) :
    Lit (.inl (i, j)) ∧ Lit (.inr (i, j)) := by
  obtain ⟨p⟩ := filter_exists ho (by omega)
  let k := max 3 (i.val + 2)
  have hj : k < j.val := by unfold k; omega
  have hr : k < j.rev.val := by unfold k; omega
  let v := p.toWindow.sample ho j hj
  let u := p.toWindow.sample ho j.rev hr
  obtain ⟨d, w, hd, c, e⟩ := cut (halfKey m) (i.val + 1) (by omega)
  rw [Nat.add_sub_cancel] at c
  have plus : Modulo 2 1 (v.val ((halfKey m)^(i.val + 3))) 1 := by
    change Modulo 2 1 (observe j _) 1
    rw [far j h]
    exact odd_mean ho
  obtain ⟨a, b'⟩ := signals v u (by unfold k; omega) c (by unfold k; omega)
    p.l_series p.a_series p.l_close p.a_close plus
  have f := farther hg p (show i.val + 2 < j.val by omega) (show i.val + 1 < j.rev.val by omega)
  dsimp only at f
  simp only [zig_scale e] at f
  obtain ⟨f₁, f₂, f₃, f₄⟩ := f
  let D₀ : ℝ := (-1 : ℝ)^(i.val + 1) * d
  have nz : D₀ ≠ 0 := by unfold D₀; exact mul_ne_zero (pow_ne_zero _ (by norm_num)) (by positivity)
  have nt : size m / D₀ ≠ 0 := div_ne_zero (by unfold size; positivity) nz
  have X : size m / D₀ * flow (A m, B m) (.inl (i, j)) = beam v u w p.l p.mass := by
    rw [div_mul_eq_mul_div, f₁, div_eq_iff nz]
    dsimp only [beam, readAt, v, u, Window.sample, D₀]
    ring
  have Y : size m / D₀ * flow (A m, C m) (.inl (i, j)) = across v u w p.mass := by
    rw [div_mul_eq_mul_div, f₂, div_eq_iff nz]
    dsimp only [across, readAt, v, u, Window.sample, D₀]
    ring
  constructor
  · refine ⟨_, nt, ?_⟩
    have Z : size m / D₀ * flow (E m, D m) (.inl (i, j)) = moved v w p.l p.mass := by
      rw [div_mul_eq_mul_div, f₃, div_eq_iff nz]
      dsimp only [moved, readAt, readNext, v, Window.sample, D₀]
      ring
    rw [X, Y, Z]
    exact a
  · refine ⟨_, nt, ?_⟩
    have Z : size m / D₀ * flow (E m, D m) (.inr (i, j)) = other v w p.l p.mass := by
      rw [div_mul_eq_mul_div, f₄, div_eq_iff nz]
      dsimp only [other, readAt, readNext, v, Window.sample, D₀]
      ring
    rw [Z, flow_transpose, flow_transpose (A m, C m)]
    change Bright (_ * flow (A m, C m) _) (_ * flow (A m, B m) _) _
    rw [X, Y]
    exact b'.swap

end Fault.Arithmetic.Slice

/- Parity distinguishes two nonzero projective classes, even after arbitrary sign changes. -/
namespace Fault.Arithmetic.Slice
open Q2 hiding B C

open Grid
variable {m : ℕ}

variable {a b c u v w t : ℝ}

def Dark (a b c : ℝ) :=
  Modulo 2 1 (a + b) 0 ∧ (Modulo 2 1 a 1 ∨ Modulo 2 1 c 1)

theorem sign_digit (a : ℝ) (h : Regular 2 a) : Modulo 2 1 (|a|-a) 0 := by
  rcases le_total a 0 with l|l
  · exact ⟨-a, h.neg, by rw [abs_of_nonpos l]; norm_num; ring⟩
  rw [abs_of_nonneg l, sub_self]
  exact .zero _ _

theorem sign_mod {r : ℤ} (h : Modulo 2 1 a r) : Modulo 2 1 |a| r := by
  simpa using h.add (sign_digit a h.regular)

theorem sign_sum {r : ℤ} (h : Modulo 2 1 (a + b) r) (x : Regular 2 a) (y : Regular 2 b) :
    Modulo 2 1 (|a|+|b|) r := by
  rw [show |a|+|b| = a + b + (|a|-a) + (|b|-b) by ring]
  simpa only [add_zero] using (h.add (sign_digit a x)).add (sign_digit b y)

theorem reg_ratio (h : Regular 2 u) (d : Modulo 2 1 a 1) (e : |u|= t * |a|) :
    Regular 2 t := by
  obtain ⟨x, y⟩ := (sign_mod d).unit_inv
  have z : Regular 2 |u| := by
    rcases le_total u 0 with l|l
    · rw [abs_of_nonpos l]; exact h.neg
    · rwa [abs_of_nonneg l]
  simpa only [e, mul_assoc, mul_inv_cancel₀ x, mul_one] using z.mul y

theorem contrast (d : Dark a b c) (r : Regular 2 a) (s : Regular 2 b)
    (h : Bright u v w) (x : |u|= t * |a|) (y : |v|= t * |b|) (z : |w|= t * |c|) : False := by
  have p := sign_sum h.2.2.2 h.1 h.2.1
  rw [x, y, ← mul_add] at p
  have q : Regular 2 t := d.2.elim (fun e => reg_ratio h.1 e x) (fun e => reg_ratio h.2.2.1 e z)
  obtain ⟨k, bk, ek⟩ := sign_sum d.1 r s
  have m₀ : Modulo 2 1 (t * (|a|+|b|)) 0 := ⟨_, q.mul bk, by rw [ek]; norm_num; ring⟩
  exact (by decide : ¬ (2 : ℤ)^1 ∣ (1 : ℤ) - 0) (p.unique m₀)

theorem exclude {e f : Edge m} (h : MatchShift e f t) (ht : 0 < t) (b : Lit f) {z : ℝ}
    (hz : z ≠ 0) (r : Regular 2 (z * flow (A m, B m) e)) (s : Regular 2 (z * flow (A m, C m) e))
    (d : Dark (z * flow (A m, B m) e) (z * flow (A m, C m) e) (z * flow (E m, D m) e)) : False := by
  obtain ⟨p, _, q⟩ := b
  have eq {u v : ℝ} (e : |u|= t * |v|) : |p * v|= |p| / (|z| * t) * |z * u| := by
    rw [abs_mul, abs_mul, e]
    field_simp
    ring
  exact contrast d r s q (eq h.1) (eq h.2.1) (eq h.2.2)

end Fault.Arithmetic.Slice

/- The second and third top cuts have the opposite parity to the wedge. -/
namespace Fault.Arithmetic.Slice
open Q2 hiding B C

open Grid
variable {m : ℕ}

variable {g : Field m (m + 1)}

theorem tips (hg : Green g) (ho : (m + 2) % 2 = 1) (hm : 4 ≤ m) (i : Row m) :
    Modulo 2 1 (8 * size m * g i 0) (if i.val = 1 then 1 else 0) ∧
    Modulo 2 1 (8 * size m * g i (Fin.rev 0)) (if i.rev.val = 1 then 1 else 0) := by
  obtain ⟨p⟩ := filter_exists ho (by omega)
  have a (j : Axis m) {s : ℤ} (h : Modulo 2 1 (walk m (i.val + 1) j) s) :
      Modulo 2 1 (8 * size m * g i j) s := by
    obtain ⟨x, r, e⟩ := boundary_digit hg ho p i j
    obtain ⟨y, b, d⟩ := h
    exact ⟨x + y, r.add b, by rw [e, d]; norm_num; ring⟩
  exact ⟨a _ (walk_first (by omega) i), a _ (walk_last (by omega) i)⟩

theorem third (hg : Green g) (ho : (m + 2) % 2 = 1) (hm : 4 ≤ m) (i : Row m) (hi : i.val = 2) :
    Modulo 2 1 (8 * size m * flow (E m, D m) (.inl (i, 0))) 1 := by
  have h := (tips hg ho hm i).1
  have d := (tips hg ho hm i.rev).2
  have u := (tips hg ho hm (prev i)).1
  have v := (tips hg ho hm (next i)).1
  have p : (prev i).val = 1 := by rw [← ix_fin i, ix_prev (by omega), ix_val (by omega)]; omega
  have q : (next i).val = 3 := by rw [← ix_fin i, ix_next (by omega), ix_val (by omega)]; omega
  simp only [Fin.rev_rev, hi, p, q, if_pos rfl, if_neg (show (2 : ℕ) ≠ 1 by decide),
    if_neg (show (3 : ℕ) ≠ 1 by decide)] at h d u v
  have a : i ≠ 0 := by rw [Ne, Fin.ext_iff, Fin.val_zero]; omega
  have b : i ≠ Fin.last m := by rw [Ne, Fin.ext_iff, Fin.val_last]; omega
  rw [hg.ED, strike, line, if_neg (by simp [a]), if_neg (by simp [b])]
  convert (h.add d).sub ((h.sub u).add (h.sub v)) using 1
  ring

theorem near_exclude {i : Row m} (hi : i.val = 1 ∨ i.val = 2)
    (ho : (m + 2) % 2 = 1) (hm : 4 ≤ m) {t : ℝ} {e : Edge m} (b : Lit e)
    (ht : 0 < t) (h : MatchShift (.inl (i, 0)) e t) : False := by
  obtain ⟨g, hg⟩ := green_exists m
  obtain ⟨u, v⟩ := tips hg ho hm i
  have w := (tips hg ho hm i.rev).1
  have n : i.rev.val ≠ 1 := by rw [Fin.val_rev]; omega
  rw [if_neg n] at v w
  have a : Modulo 2 1 (8 * size m * flow (A m, B m) (.inl (i, 0)))
      (if i.val = 1 then 1 else 0) := by
    rw [hg.AB, top, mul_add]
    simpa only [add_zero] using u.add w
  have c : Modulo 2 1 (8 * size m * flow (A m, C m) (.inl (i, 0)))
      (if i.val = 1 then 1 else 0) := by
    rw [hg.AC, side, mul_sub]
    simpa only [sub_zero] using u.sub v
  refine exclude h ht b (by unfold size; positivity : 8 * size m ≠ 0) a.regular c.regular ⟨?_, ?_⟩
  · apply (a.add c).changeInt
    split <;> decide
  rcases hi with l|l
  · left; rwa [if_pos l] at a
  exact Or.inr (third hg ho hm i l)

end Fault.Arithmetic.Slice

/- A collision with a second or third top cut forces the folded transverse coordinate close to the
main diagonal. -/
namespace Fault.Arithmetic.Slice
open Q2 hiding B C

open Grid
variable {m : ℕ}

open Region

theorem top_barrier (ho : m % 2 = 1) (hm : 4 ≤ m)
    {s u : Site m} (hs : s.j = 0) (hi : s.i.val = 1 ∨ s.i.val = 2)
    {r : Region} (hr : r = south ∨ r = east) {t : ℝ} (ht : 0 < t)
    (h : MatchShift (locate north s) (locate r u) t) :
    u.j.val ≤ u.i.val + 2 ∨ u.j.val ≤ 3 := by
  by_contra! hy
  obtain ⟨g, hg⟩ := green_exists m
  have e : u.j.val < u.j.rev.val := u.upper
  have f : (m + 2) % 2 = 1 := by omega
  have a := wedge hg f (i := u.i) (j := u.j.rev) (by omega) (by rw [Fin.rev_rev]; omega)
    (by rw [Fin.rev_rev]; omega)
  have b : Lit (locate r u) := by rcases hr with rfl|rfl; exact a.1; exact a.2
  rw [locate, hs] at h
  exact near_exclude hi f hm b ht h

end Fault.Arithmetic.Slice

/- Concavity on the far boundary of the Dirichlet square. -/
namespace Fault.Grid

variable {m : ℕ} {s : Field m m} {g : Field m (m + 1)}

theorem Kernel.last_entry (hs : Kernel true s) (h : 0 < m) :
    s (prev (Fin.last m)) (Fin.last m) = 2 * s (Fin.last m) (Fin.last m) := by
  have ne : (0 : Row m) ≠ Fin.last m := by simp [h.ne']
  have e := hs (Fin.last m) (Fin.last m)
  simp only [rect, line, next_last, mass, ne, Ne.symm ne, false_and, true_and, if_true, if_false] at e
  linarith only [e, Square.kernel_symm hs (Fin.last m) (prev (Fin.last m))]

theorem Kernel.last_bends (hs : Kernel true s) {i : Row m}
    (hi : i ≠ 0) (hl : i ≠ Fin.last m) :
    s (Fin.last m) (prev i) + s (Fin.last m) (next i) < 2 * s (Fin.last m) i := by
  have h : 0 < m := by
    have := Fin.pos_of_ne_zero hi
    omega
  have nz : (0 : Row m) ≠ Fin.last m := by simp [h.ne']
  have e := hs (Fin.last m) i
  simp only [rect, line, next_last, mass, nz, Ne.symm nz, hi, hl, false_and, true_and, if_true, if_false] at e
  have a := hs.tp (prev_lt nz.symm) (lt_of_le_of_ne (Fin.le_last _) hl)
  rw [hs.last_entry h] at a
  have c : 2 * s (Fin.last m) i < s (prev (Fin.last m)) i := by
    apply lt_of_mul_lt_mul_right _ (hs.pos (Fin.last m) (Fin.last m)).le
    linarith only [a]
  linarith

theorem middle_step {k : Row m} (h : k.succ.rev = k.succ) :
    k.rev.castSucc = k.succ ∧ k.rev = next k ∧ k = prev k.rev ∧ k < k.rev := by
  rw [Fin.rev_succ] at h
  have d : k.rev = next k := by
    induction k using Fin.lastCases with
    | last =>
      have e := congrArg Fin.val h
      simp at e
    | cast k => rw [next_cast]; have e := congrArg Fin.val h; exact Fin.ext e
  have f := congrArg Fin.rev d
  rw [Fin.rev_rev, rev_next] at f
  exact ⟨h, d, f, by have := congrArg Fin.val h; exact Nat.lt_of_succ_le this.ge⟩

theorem Kernel.middle_gap (hs : Kernel true s) (b : BoundaryGap s)
    {k : Row m} (h : k.succ.rev = k.succ) (a : k ≠ 0) (i) :
    s i k.rev - s i (next k.rev) < s i.rev k + s i.rev k.rev := by
  obtain ⟨rev, r, u, v⟩ := middle_step h
  have nz := (lt_of_le_of_lt (Fin.zero_le k) v).ne'
  have nl : k.rev ≠ Fin.last m := by
    intro e
    have ee := congrArg Fin.rev e
    simp only [Fin.rev_rev, Fin.rev_last] at ee
    contradiction
  have step (i : Row m) (hi : i ≠ Fin.last m) : i < next i ∧ prev (next i) = i := by
    induction i using Fin.lastCases with
    | last => contradiction
    | cast j => rw [next_cast, prev_succ]; exact ⟨Fin.castSucc_lt_succ j, rfl⟩
  obtain ⟨lt, t⟩ := step _ nl
  have init : s 0 k.rev - s 0 (next k.rev) < s (Fin.last m) k + s (Fin.last m) k.rev := by
    have c := hs.last_bends a (v.trans_le (Fin.le_last _)).ne
    have d := hs.last_bends nz nl
    rw [← r] at c
    rw [← u] at d
    have l : (prev k).succ = k.castSucc := (before_cast k a).2
    have q : (prev k).succ < (prev k).succ.rev := by
      rw [l, Fin.rev_castSucc]
      exact (Fin.castSucc_lt_succ _).trans (Fin.succ_lt_succ_iff.mpr v)
    have z := b _ q
    rw [rev_prev] at z
    rw [t] at z
    linarith only [z, c, d]
  rcases (Fin.zero_le i).eq_or_lt with eq | e
  · rw [← eq, Fin.rev_zero]
    exact init
  apply lt_of_mul_lt_mul_right _ (hs.pos 0 (next k.rev)).le
  have c := hs.mirror e (next k.rev) k
  have d := hs.mirror e (next k.rev) k.rev
  rw [Fin.rev_zero] at c d
  linarith only [hs.tp e lt, c, d, mul_lt_mul_of_pos_left init (hs.pos i (next k.rev))]

theorem Green.positive_end (hg : Green g) (b : BoundaryGap (fun i => diff (g i)))
    {k : Row m} (h : k.succ.rev = k.succ) (a : k ≠ 0) (i) :
    0 < bottomPerturb g i k.castSucc := by
  obtain ⟨rev, _, _, v⟩ := middle_step h
  have p : prev (next k.rev) = k.rev := by
    have aux (x : Row m) (hx : x ≠ Fin.last m) : prev (next x) = x := by
      induction x using Fin.lastCases with
      | last => contradiction
      | cast => simp
    apply aux
    intro e
    exact a (by simpa using congrArg Fin.rev e)
  have l : (prev k).succ = k.castSucc := (before_cast k a).2
  have q : (prev k).succ < (prev k).succ.rev := by
    rw [l, Fin.rev_castSucc]
    exact (Fin.castSucc_lt_succ _).trans (Fin.succ_lt_succ_iff.mpr v)
  have eq := hg.pulse i q
  rw [l, rev_prev, p] at eq
  rw [bottomPerturb, eq, sub_pos, side, Fin.rev_castSucc]
  have z := hg.dirichlet.middle_gap b h a i
  simp only [diff, rev] at z ⊢
  linarith only [z]

theorem Green.positive_gap (hg : Green g) (b : BoundaryGap (fun i => diff (g i)))
    {k : Row m} (h : k.succ.rev = k.succ) (a : k ≠ 0) (s : Site m) :
    0 < bottomPerturb g s.i s.j := by
  have d : s.j < k.succ := by
    by_contra! e
    have p := Fin.rev_le_rev.mpr e
    rw [h] at p
    exact not_lt_of_ge (p.trans e) s.upper
  apply cap_positive (t := k.castSucc) (hg.positive_end b h a) _ _ _ (Nat.le_of_lt_succ d)
  intro i j hj
  have e := hj.trans (Fin.castSucc_lt_succ k)
  have v : j < j.rev := e.trans (by simpa [h] using Fin.rev_lt_rev.mpr e)
  rw [hg.extra_lap _ _ (no_zero_rev v)]
  exact mass_nonneg ..

theorem Green.south_test (hg : Green g) (b : BoundaryGap (fun i => diff (g i)))
    {k : Row m} (h : k.succ.rev = k.succ) (a : k ≠ 0) (s : Site m) :
    magnitude (locate .south s) .north < extra (locate .south s) := by
  rw [hg.table, pattern, extra, displaced, locate, hg.ED]
  have u := hg.positive_gap b h a s
  apply lt_of_lt_of_le _ (le_abs_self _)
  simp only [Z, bottom, top, bottomPerturb, side, Fin.rev_rev] at u ⊢
  linarith

end Fault.Grid

/- The two edges at A have extreme ratios within the upper and left sectors. -/
namespace Fault.Grid

variable {m : ℕ} {g : Field m (m + 1)}

def home (m) : Site m := ⟨0, 0, by rw [Fin.rev_zero]; exact Nat.succ_pos _⟩

def slope (g : Field m (m + 1)) (i j) := side g i j / top g i j

private theorem ratio_step {a b c u v w : ℝ} (ha : 0 < a) (hu : 0 < u)
    (hb : 0 < b) (hv : 0 < v) (hw : 0 < u - w)
    (e : u * c < a * w) (f : u * b < a * v) : (u - w) / (u + v) < (a - c) / (a + b) := by
  apply (div_lt_div_iff₀ (add_pos hu hv) (add_pos ha hb)).mpr
  apply lt_of_mul_lt_mul_right _ hu.le
  linarith only [mul_lt_mul_of_pos_right e (add_pos hu hv), mul_lt_mul_of_pos_left f hw]

theorem Green.slope_falls (hg : Green g) {i k : Row m} {j : Axis m} (h : i < k)
    (u : j < j.rev) : slope g k j < slope g i j :=
  ratio_step (hg.pos i j) (hg.pos k j) (hg.pos i.rev j) (hg.pos k.rev j)
    (hg.side_pos k u) (hg.tp h u) (hg.mirror h j j)

theorem Green.slope_start (hg : Green g) (hm : 0 < m) {j : Axis m} (a : 0 < j)
    (u : j < j.rev) : slope g 0 j < slope g 0 0 := by
  have v : (0 : Row m) < Fin.last m := hm
  have b := mul_lt_mul_of_pos_right (hg.decreases 0 a) (hg.pos 0 (0 : Axis m).rev)
  have d := mul_lt_mul_of_pos_left (hg.decreases 0 (Fin.rev_lt_rev.mpr a)) (hg.pos 0 0)
  apply ratio_step (hg.pos 0 0) (hg.pos 0 j) (hg.pos (Fin.last m) 0)
      (hg.pos (Fin.last m) j) (hg.side_pos 0 u) (b.trans d)
  exact (mul_comm _ _).trans_lt (hg.tp v a)

theorem Green.slope_peak (hg : Green g) (hm : 0 < m) (s : Site m)
    (he : s ≠ home m) : slope g s.i s.j < slope g 0 0 := by
  have q := s.upper
  rcases (Fin.zero_le s.j).eq_or_lt with j | j
  · have ne : (0 : Row m) ≠ s.i := by
      intro i
      apply he
      cases s
      exact (Site.mk.injEq ..).mpr ⟨i.symm, j.symm⟩
    rw [← j] at q ⊢
    exact hg.slope_falls (lt_of_le_of_ne (Fin.zero_le _) ne) q
  · have l := hg.slope_start hm j q
    rcases (Fin.zero_le s.i).eq_or_lt with i | i
    · rwa [← i]
    · exact (hg.slope_falls i q).trans l

theorem Green.home_low (hg : Green g) (hm : 0 < m) :
    extra (locate .north (home m)) < side g 0 0 := by
  have s := hg.dirichlet.start hm
  have p := hg.dirichlet.pos 0 (next 0)
  have a : (1 : Axis m) < Fin.last (m + 1) :=
    show (0 : Row m).succ.val < (Fin.last (m + 1)).val by simp [hm]
  have f : (0 : Row m).succ = (1 : Axis m) := rfl
  have d : 0 < 2 * (g 0 0 - g 0 1) - 1 / 2 := by
    rw [s] at p
    simpa only [diff, Fin.castSucc_zero, f] using p
  have z := hg 0 0
  change strike g 0 0 + liftY g 0 0 = _ at z
  simp [mass, liftY, line, next_first] at z
  rw [extra, displaced, locate, home, abs_of_neg (shifted_first m), hg.ED]
  simp only [side, Fin.rev_zero]
  linarith only [z, hg.origin, d, hg.decreases 0 a]

end Fault.Grid

/- The first edge of either orientation can be recognized separately. -/
namespace Fault.Grid

open Region
variable {m k : ℕ} {g : Field m (m + 1)} {r q : Region} {s : Site m} {t : ℝ}

theorem extra_first (m : ℕ) :
    extra (locate west (home m)) = extra (locate north (home m)) := by
  change |flow (E m, D m) (.inr (0, 0))| = |flow (E m, D m) (.inl (0, 0))|
  rw [← neg_eq_of_add_eq_zero_left (at_origin m), abs_neg]

theorem Green.small_first (hg : Green g) (hm : 0 < m) (a : r = north ∨ r = west) :
    extra (locate r (home m)) < magnitude (locate r (home m)) north ∧
    extra (locate r (home m)) < magnitude (locate r (home m)) west := by
  have h : extra (locate north (home m)) < X g (home m) := hg.home_low hm
  have c : 0 < Y g (home m) := hg.side_pos _ (home m).upper
  have d : 0 < Z g (home m) := hg.bottom_pos ..
  rcases a with rfl | rfl <;> simp only [hg.table, pattern, extra_first] <;>
    constructor <;> linarith

theorem Green.not_lower (hg : Green g) (h : Half m k)
    (b : BoundaryGap (fun i => diff (g i))) (a : r = north ∨ r = west)
    (ht : 0 < t) (v : MatchShift (locate r (home m)) (locate q s) t) :
    q = north ∨ q = west := by
  have ord := h.order
  have ⟨d, e⟩ := hg.small_first (by omega) a
  rw [v.2.2, v.1] at d
  rw [v.2.2, v.2.1] at e
  cases q
  · exact .inl rfl
  · let u := ix m k
    have h₀ : u.succ.rev = u.succ := by
      change (ix m k).succ.rev = _
      rw [Fin.ext_iff, Fin.val_rev, Fin.val_succ, ix_val (by omega : k ≤ m)]
      omega
    have z : u ≠ 0 := by
      have := h.tall
      change ix m k ≠ 0
      rw [Ne, Fin.ext_iff, ix_val (by omega : k ≤ m), Fin.val_zero]
      omega
    exact (d.asymm (mul_lt_mul_of_pos_left (hg.south_test b h₀ z s) ht)).elim
  · exact .inr rfl
  · have g₀ : magnitude (locate east s) west < extra (locate east s) := by
      rw [hg.table, pattern, hg.east_extra h.axis]
      exact lt_add_of_pos_right _ (add_pos (hg.side_pos _ s.upper) (hg.pulse_positive h.axis _ s.upper))
    exact (e.asymm (mul_lt_mul_of_pos_left g₀ ht)).elim

theorem Green.home_match (hg : Green g) (h : Half m k)
    (b : BoundaryGap (fun i => diff (g i))) (a : r = north ∨ r = west)
    (ht : 0 < t) (v : MatchShift (locate r (home m)) (locate q s) t) :
    r = q ∧ s = home m := by
  have l := hg.not_lower h b a ht v
  have diff (w z : Site m)
      (e : MatchShift (locate north w) (locate west z) t) : False := nw_impossible ht e
  have o := h.order
  have aux (u : X g (home m) = t * X g s)
      (w : Z g (home m) + X g (home m) + Y g (home m) = t * (Z g s + X g s + Y g s)) :
      s = home m := by
    by_contra he
    have comp := hg.slope_peak (by omega) s he
    change slope g s.i s.j < slope g (home m).i (home m).j at comp
    simp only [slope, linear_identity] at comp
    simp only [X, Y, Z] at u w
    rw [w, u, mul_div_mul_left _ _ ht.ne'] at comp
    exact lt_irrefl _ comp
  rcases a with rfl | rfl <;> rcases l with rfl | rfl
  · simp only [MatchShift, hg.table, pattern] at v
    exact ⟨rfl, aux v.2.1 v.1⟩
  · exact (diff _ _ v).elim
  · exact (nw_impossible (inv_pos.mpr ht) (v.reverse ht)).elim
  · simp only [MatchShift, hg.table, pattern] at v
    exact ⟨rfl, aux v.1 v.2.1⟩

end Fault.Grid

/- A sufficient criterion for separating upper and lower horizontal faults. -/
namespace Fault.Grid.Rim

variable {m n : ℕ}

open Region Arithmetic.Slice
variable {g : Field m (m + 1)} {k : ℕ} {s u : Site m} {t : ℝ}

theorem pair (hg : Green g) (p : Half m k) (f : s ≠ home m)
    (h : MatchShift (locate north s) (locate south u) t) :
    top g s.i s.j = t * bottom g u.i u.j ∧
    side g s.i s.j = t * side g u.i u.j ∧
    -(side g s.i.rev s.j + strike g s.i s.j) = t * bottomPerturb g u.i u.j := by
  have h₁ := h.1
  have h₂ := h.2.1
  have h₃ := h.2.2
  simp only [hg.table, pattern, X, Y, Z] at h₁ h₂
  rw [← linear_identity] at h₁
  have e : s.i ≠ 0 ∨ s.j ≠ 0 := by
    by_contra! q
    apply f
    cases s
    exact (Site.mk.injEq ..).mpr q
  have r := p.order
  rw [hg.south_extra p, extra, locate, displaced, abs_of_pos (shifted_horizontal (by omega)
    _ _ e), hg.ED, Z] at h₃
  refine ⟨h₁, h₂, ?_⟩
  unfold top at h₁
  unfold side
  linarith only [h₁, h₃]

theorem different (hg : Green g) (ht : 0 < t) {c : ℝ}
    (a : 0 < upper c g s.i s.j) (b : c * side g u.i u.j < bottomPerturb g u.i u.j)
    (r : side g s.i s.j = t * side g u.i u.j)
    (w : -(side g s.i.rev s.j + strike g s.i s.j) = t * bottomPerturb g u.i u.j) : False := by
  unfold upper at a
  linarith only [a, hg.side_pos s.i.rev s.upper, w,
    congrArg (fun x => c * x) r, mul_lt_mul_of_pos_left b ht]

theorem exclude_ns (hg : Green g) (p : Half m k) (hm : 4 ≤ m)
    (l : Local g) (z : Tests g k) (ht : 0 < t) (f : s ≠ home m) :
    ¬MatchShift (locate north s) (locate south u) t := by
  intro h
  obtain ⟨v, r, w⟩ := pair hg p f h
  have a : coord g u.i u.j < 1 := by
    apply (div_lt_one (hg.bottom_pos ..)).mpr
    apply lt_of_mul_lt_mul_left _ ht.le
    rw [← r, ← v, linear_identity]
    linarith only [hg.side_pos s.i.rev s.upper, hg.bottom_pos s.i s.j]
  by_cases b : rare s.i s.j
  · obtain ⟨q, d⟩ := rare_upper l s b
    have high : threshold < coord g u.i u.j := by
      apply (lt_div_iff₀ (hg.bottom_pos ..)).mpr
      apply lt_of_mul_lt_mul_left _ ht.le
      rw [mul_left_comm, ← v, ← r]
      exact d
    have order := p.order
    have e := top_barrier (by omega) hm (Fin.ext b.2) b.1 (Or.inl rfl) ht h
    exact different hg ht q (narrow hg p z u a high e) r w
  exact different hg ht (general_upper hg hm p.axis l s b) (broad hg p z u a) r w

end Fault.Grid.Rim
