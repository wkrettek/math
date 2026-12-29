import GridFault.Odd.Wedge

/-!
# Recurrences and comparison of vertical slices
-/

noncomputable section

/- The defining transfer identities also determine both factors before truncation. -/
namespace Fault.Arithmetic.Slice
open Q2 Finset

variable {m : ℕ}

set_option maxHeartbeats 1000000 in
theorem Filter.exact_factors (p : Filter m) (h : (m + 2) % 2 = 1) :
    total p.f.t p.w (m + 2) 0 * p.l = 1 ∧
    p.a = p.l * (((m + 2 : ℕ) : Mat m)^2 * total p.f.t p.w (m + 2) 1) := by
  let n := m + 2
  let r := turn m
  let z := halfKey m
  have s : shift m = -(key m - 4) := by unfold shift; ring
  have t : r^2 = 1 := turn_sq m
  have b : z * p.f.t = 1 := p.zt
  have a := p.solve
  have c := p.reflect
  have q := shiftedP (by omega) (vanishes m) (turns m) p.unit p.eq
  have u := shiftedQ (by omega) (vanishes m) (turns m) p.unit p.eq
  rw [s, Pneg, (Nat.odd_iff.mpr h).neg_one_pow, neg_neg, one_mul, q] at a
  rw [s, Qneg, (Nat.odd_iff.mpr h).neg_one_pow, u] at c
  constructor
  · apply nat_cancel (z := n) (by omega)
    apply twice_cancel
    calc
      _ = 2 * (n : Mat m) * r^2 * (z * p.f.t)^2 * (total p.f.t p.w n 0 * p.l) := by rw [t, b]; ring
      _ = 2 * ((n : Mat m) * 1) := by dsimp [r, z, n]; linear_combination -a
  · have l : -2 * z^2 * p.l - 4 * (p.l * ((n : Mat m)^2 * total p.f.t p.w n 1)) =
        -2 * z^2 * p.l - 4 * p.a := by
      calc
        _ = -2 * r^2 * z^2 * p.l - 4 * r^2 * (z * p.f.t)^2 * (p.l * ((n : Mat m)^2 * total p.f.t p.w n 1)) := by
          rw [t, b]; ring
        _ = -2 * z^2 * p.l - 4 * (z * p.f.t)^2 * p.a := by dsimp [r, z, n]; linear_combination c
        _ = _ := by rw [b]; ring
    apply twice_cancel
    apply twice_cancel
    linear_combination l

end Fault.Arithmetic.Slice

/- Expansion to five binary digits. All divisions in the coefficient check have odd denominators. -/
namespace Fault.Arithmetic.Slice
open Q2 Finset

variable {m n : ℕ} {K : Op m} {w x b l a : Cen K} {f : Point K}

theorem square_odd (K : Op m) (h : n % 2 = 1) :
    ∃ b : Cen K, RC b ∧ (n : Cen K)^2 = 1 + 8 * b := by
  have e : n = 4 * (n / 4) + 1 ∨ n = 4 * (n / 4) + 3 := by omega
  rcases e with t|t
  · refine ⟨_, RC.nat (2 * (n / 4)^2 + n / 4), ?_⟩
    have a := congrArg (fun i : ℕ => (i : Cen K)) t
    dsimp only at a
    push_cast at a ⊢
    rw [a]; ring
  refine ⟨_, RC.nat (2 * (n / 4)^2 + 3 * (n / 4) + 1), ?_⟩
  have a := congrArg (fun i : ℕ => (i : Cen K)) t
  dsimp only at a
  push_cast at a ⊢
  rw [a]; ring

theorem triple {k : ℕ} {r : Cen K} (h : RC r) (e : 3 * x = 3 * w + (k : Cen K) * r) :
    ∃ u : Cen K, RC u ∧ x = w + (k : Cen K) * u := by
  have s : Regular 2 ((3 : ℝ)⁻¹) := by
    simpa using (Regular.one 2).div_odd (r := 3) (by decide)
  have p : 3 * cs (K := K) ((3 : ℝ)⁻¹) = 1 := by
    rw [cs, ← map_ofNat (algebraMap ℝ (Cen K)) 3, ← map_mul]; norm_num
  refine ⟨_, (RC.real s).mul h, ?_⟩
  change x = w + (k : Cen K) * (cs ((3 : ℝ)⁻¹) * r)
  linear_combination cs ((3 : ℝ)⁻¹) * e - (x - w) * p

def approx (x : Cen K) := 1 + 6 * x + 36 * x^2 + 208 * x^3 + 16 * x^4

set_option maxHeartbeats 1000000 in
theorem body (rx : RC x) (rw' : RC w) (rb : RC b)
    (ww : (1 - (2 * x)^2) * w = 1) (hn : (n : Cen K)^2 = 1 + 8 * b) :
    ∃ r, RC r ∧
      3 * w + 3 * (2 * x) * J w n 2 + 2 * (2 * x)^2 * J w n 3 + (2 * x)^3 * J w n 4 =
        3 * approx x + 32 * r := by
  refine ⟨20 * b * w^3 * x^3 + 2 * b * w^2 * x^2 + 105 * w^4 * x^5 + 15 * w^3 * x^4 + 15 * w^3 * x^3 +
      9 * w^2 * x^5 + 3 * w^2 * x^2 + 6 * w * x^6 + 18 * w * x^5 - 15 * x^3 - 3 * x^2, ?_, ?_⟩
  · regular_poly
  simp only [J, hn, approx]
  push_cast
  linear_combination (840 * w^3 * x^3 + 120 * w^2 * x^2 + 72 * w * x^3 + 18 * w * x + 48 * x^4 + 144 * x^3+
    12 * x^2 + 18 * x + 3) * ww

/- Five bits of the inversion factor and two of the additional reflection correction. -/

theorem gammas (K : Op m) :
    3 * cs (K := K) (γ 2) = 2 ∧ 3 * cs (K := K) (γ 3) = 1 ∧
    ∃ v : Cen K, RC v ∧ 3 * cs (K := K) (γ 4) = 2 * v := by
  have e (i : ℕ) : 3 * cs (K := K) (γ i) = cs (3 * γ i) := by rw [cs, cs, map_mul, map_ofNat]
  have a : Regular 2 ((1 : ℝ) / 5) := by simpa using (Regular.one 2).div_odd (r := 5) (by decide)
  refine ⟨?_, ?_, _, RC.real a, ?_⟩
  · rw [e, show 3 * γ 2 = 2 by norm_num [γ, Nat.factorial], cs, map_ofNat]
  · rw [e, show 3 * γ 3 = 1 by norm_num [γ, Nat.factorial], cs, map_one]
  rw [e, show 3 * γ 4 = 2 * (1 / 5) by norm_num [γ, Nat.factorial], cs, map_mul, map_ofNat]
  rfl

theorem model (h : Series2 f w) (ww : W f.t * w = 1) (rx : RC x) (e : f.t = 2 * x)
    (ho : n % 2 = 1) (hn : 5 < n) :
    ∃ d, RC d ∧ total f.t w n 0 = approx x + 32 * d := by
  obtain ⟨b, rb, v⟩ := square_odd K ho
  rw [W, e] at ww
  obtain ⟨r, u, j⟩ := body rx h.reg rb ww v
  obtain ⟨a, q, l⟩ := tail h 0 5 hn
  obtain ⟨g₂, g₃, z, rz, g₄⟩ := gammas K
  have rw' := (h.Jreg n 5).reg
  have rq := q.reg
  have b' : RC (r + z * x^4 * J w n 5 + 3 * x^5 * a) :=
      (u.add ((rz.mul (rx.pow 4)).mul rw')).add (((RC.lit 3).mul (rx.pow 5)).mul rq)
  apply triple (k := 32) b'
  rw [l]
  simp only [sum_range_succ, sum_range_zero, zero_add, Nat.add_zero,
    (coeff01 K).1, (coeff01 K).2, pow_zero, pow_one, e, mul_one, one_mul]
  rw [show J w n 1 = w by rfl]
  linear_combination j + (2 * x)^2 * J w n 3 * g₂ + (2 * x)^3 * J w n 4 * g₃ +
    (2 * x)^4 * J w n 5 * g₄

set_option maxHeartbeats 1000000 in
theorem short_model (h : Series2 f w) (ww : W f.t * w = 1) (rx : RC x) (e : f.t = 2 * x)
    (ho : n % 2 = 1) (hn : 5 < n) :
    ∃ d, RC d ∧ (n : Cen K)^2 * total f.t w n 1 = 1 + 4 * d := by
  obtain ⟨b, rb, v⟩ := square_odd K ho
  rw [W, e] at ww
  obtain ⟨a, q, l⟩ := tail h 1 2 (show 2 < n by omega)
  have g₂ := (gammas K).1
  have rw' := h.reg
  have rq := q.reg
  have b' : RC (24 * b * w^2 * x + 6 * b * w + 3 * w^2 * x + 3 * w * x^2 + 3 * (n : Cen K)^2 * x^2 * a) := by
    regular_poly
  apply triple (k := 4) b'
  rw [l, v]
  simp only [sum_range_succ, sum_range_zero, zero_add, (coeff01 K).2, pow_zero,
    pow_one, e, mul_one, one_mul]
  rw [show J w n 1 = w by rfl, show J w n 2 = 3 * w^2 by
      simp only [J, Nat.cast_zero, mul_zero, zero_add, add_zero]; ring]
  linear_combination 3 * ww + (1 + 8 * b) * (2 * x) * (3 * w^2) * g₂

end Fault.Arithmetic.Slice

/- Short expansions in the inverse of the path adjacency. -/
namespace Fault.Arithmetic.Slice
open Q2 Finset

variable {m : ℕ} {K : Op m} {x a b l : Cen K}

def inv5 (x : Cen K) := 1 - 6 * x + 8 * x^3
def extra5 (x : Cen K) := 1 - 6 * x + 8 * x^2 - 8 * x^3

theorem invert_five (rx : RC x) (ha : RC a) (hl : RC l) (p : (approx x + 32 * a) * l = 1) :
    ∃ r, RC r ∧ l = inv5 x + 32 * r := by
  have q : RC (inv5 x) := (RC.one.sub ((RC.lit 6).mul rx)).add ((RC.lit 8).mul (rx.pow 3))
  have t : RC (4 * x^7 + 52 * x^6 + 6 * x^5 - 37 * x^4) :=
    ((((RC.lit 4).mul (rx.pow 7)).add ((RC.lit 52).mul (rx.pow 6))).add
      ((RC.lit 6).mul (rx.pow 5))).sub ((RC.lit 37).mul (rx.pow 4))
  refine ⟨_, (hl.mul (t.add (ha.mul q))).neg, ?_⟩
  unfold inv5
  unfold approx at p
  linear_combination (1 - 6 * x + 8 * x^3) * p

theorem extra_five (rx : RC x) (ha : RC a) (hb : RC b) (hl : RC l)
    (p : l = inv5 x + 32 * a) :
    ∃ r, RC r ∧ l + 2 * (2 * x)^2 * (l * (1 + 4 * b)) = extra5 x + 32 * r := by
  refine ⟨a + x^2 * (l * b - x + 2 * x^3 + 8 * a),
    ha.add ((rx.pow 2).mul ((((hl.mul hb).sub rx).add ((RC.lit 2).mul (rx.pow 3))).add
      ((RC.lit 8).mul ha))), ?_⟩
  unfold inv5 at p
  unfold extra5
  linear_combination (1 + 8 * x^2) * p

theorem Filter.truncated (p : Filter m) (h : (m + 2) % 2 = 1) (u : 5 < m + 2) :
    ∃ x r s : Mat m, RC x ∧ key m * x = 1 ∧ RC r ∧ RC s ∧
      p.l = inv5 x + 32 * r ∧ p.mass = extra5 x + 32 * s := by
  obtain ⟨x, rx, e⟩ := p.f.twice
  have k := p.unit
  rw [e, mul_left_comm] at k
  have y : key m * x = 1 := twice_cancel (by rw [k, mul_one])
  obtain ⟨d, rd, q⟩ := model p.series p.eq rx e h u
  obtain ⟨z, rz, t⟩ := short_model p.series p.eq rx e h u
  obtain ⟨a, b⟩ := p.exact_factors h
  rw [q] at a
  rw [t] at b
  obtain ⟨r, v, f⟩ := invert_five rx rd p.l_series.reg a
  obtain ⟨s, w, g⟩ := extra_five rx v rz p.l_series.reg f
  exact ⟨x, r, s, rx, y, v, w, f, by rw [Filter.mass, e, b, g]⟩

end Fault.Arithmetic.Slice

/- The two free ends expressed by the adjacent-difference transfer. At the lower end the order of cuts
is reversed. -/
namespace Fault.Arithmetic.Slice
open Q2 Finset

open Grid
variable {m : ℕ} {g : Field m (m + 1)}

def topRow (g : Field m (m + 1)) : Vec (m + 1) := fun i => g i 0
def endRow (g : Field m (m + 1)) : Vec (m + 1) := fun i => g i (Fin.last (m + 1))

theorem bank_up (hg : Green g) :
    act (2 - key m) (topRow g) = tip m - deriv m (g 0) := by
  rw [act_sub, act_two]
  ext i
  have a := hg i 0
  have b : diff (g i) 0 = diff (g 0) i := Square.kernel_symm hg.dirichlet _ _
  have h : next (0 : Axis m) = (0 : Row m).succ := next_cast 0
  change 2 * g i 0 - (2 * g i 0 - line true (topRow g) i) = tip m i - diff (g 0) i
  rw [← b]
  have z : line true (topRow g) i + line false (g i) 0 = tip m i := by
    rw [show line true (topRow g) i + line false (g i) 0 = mass 0 0 i (0 : Axis m) from a]
    simp only [tip, pulse, mass, and_true, Fin.ext_iff, Fin.val_zero, eq_comm]
  rw [sub_sub_cancel]
  rw [← z]
  simp only [line, h, prev_zero, Bool.false_eq_true, false_and, if_false, add_zero,
    diff, Fin.castSucc_zero]
  ring

theorem bank_end (hg : Green g) :
    act (2 - key m) (endRow g) = deriv m (g (Fin.last m)) := by
  rw [act_sub, act_two]
  ext i
  have a := hg i (Fin.last (m + 1))
  have b : diff (g i) (Fin.last m) = diff (g (Fin.last m)) i :=
    Square.kernel_symm hg.dirichlet _ _
  have h : prev (Fin.last (m + 1)) = (Fin.last m).castSucc := by rw [← Fin.succ_last, prev_succ]
  have z : line true (endRow g) i + line false (g i) (Fin.last (m + 1)) = 0 := by
    rw [show line true (endRow g) i + line false (g i) (Fin.last (m + 1)) =
      mass 0 0 i (Fin.last (m + 1)) from a]
    simp [mass]
  change 2 * g i (Fin.last (m + 1)) -
      (2 * g i (Fin.last (m + 1)) - line true (endRow g) i) = diff (g (Fin.last m)) i
  rw [← b, sub_sub_cancel]
  simp only [line, h, next_last, Bool.false_eq_true, false_and, if_false, add_zero, diff,
    Fin.succ_last] at z ⊢
  linarith

theorem paid_up (hg : Green g) (p : Filter m) :
    act (2 - key m) ((8 * size m) • topRow g) =
      act (-4 * ((m + 2 : ℕ) : Mat m) * (2 - key m) + (key m)^2 * p.mass) (tip m) := by
  have a := front hg p 0
  simp only [Fin.val_zero, Nat.zero_add, Q1, zig, P1, pow_one, mul_one] at a
  rw [act_scale_v, bank_up hg]
  have z : -4 * ((m + 2 : ℕ) : Mat m) * (2 - key m) + (key m)^2 * p.mass =
      4 * (2 * ((m + 2 : ℕ) : Mat m) -
      (((m + 2 : ℕ) : Mat m) * shift m + (-1) * (halfKey m)^2 * p.mass)) := by
    unfold shift
    rw [← double_key]
    ring
  rw [z, act_mul, act_four, act_sub, ← a, act_mul, act_two, scaleNat]
  ext i
  simp only [Pi.smul_apply, smul_eq_mul, Pi.sub_apply, size]
  ring

theorem paid_end (hg : Green g) (p : Filter m) :
    act (2 - key m) ((8 * size m) • back (m + 1) (endRow g)) =
      act ((key m)^2 * p.l) (tip m) := by
  have a := rear hg p 0
  simp only [Fin.rev_zero, Fin.val_zero, Nat.zero_add, zig, P1, pow_one, mul_one] at a
  have b := congrArg (fun v => act (turn m) v) a
  dsimp only at b
  rw [act_scale_v, ← act_mul, ← mul_assoc, ← sq, turn_sq, one_mul] at b
  rw [act_scale_v, ← neg_neg (back _ _), ← reflected, act_neg_v, act_comm, bank_end hg]
  have z : (key m)^2 * p.l = -4 * ((-1) * (halfKey m)^2 * p.l) := by rw [← double_key]; ring
  rw [z, act_mul, act_neg, act_four, ← b]
  ext i
  simp only [Pi.smul_apply, smul_eq_mul, Pi.neg_apply, size]
  ring

end Fault.Arithmetic.Slice

/- Modulo 32, both boundary columns are cubic polynomials in the inverse adjacency, apart from two
source entries. -/
namespace Fault.Arithmetic.Slice
open Q2 Finset

open Grid
variable {m : ℕ} {g : Field m (m + 1)} {x k r : Mat m}

def up5 (k x : Mat m) := -k + 4 + 8 * x^2 - 16 * x^3
def dn5 (k x : Mat m) := up5 k x + 8 * x

theorem up5_mul (e : k * x = 1) :
    (2 - k) * up5 k x = k^2 * extra5 x + 32 * (x^2 - x^3) := by
  unfold up5 extra5
  linear_combination (8 * k * x^2 - 8 * k * x + 6 * k + 16 * x^2 - 8) * e

theorem dn5_mul (e : k * x = 1) :
    (2 - k) * dn5 k x = k^2 * inv5 x + 32 * (x^2 - x^3) := by
  unfold dn5 up5 inv5
  linear_combination (-8 * k * x^2 + 6 * k + 16 * x^2 - 16 * x - 8) * e

theorem screen_unit (rx : RC x) (e : k * x = 1) : IU (2 - k) := by
  obtain ⟨u, v, d⟩ := rx.neg.unit
  refine ⟨_, rx.neg.mul v, ?_⟩
  rw [← mul_assoc, show (2 - k)* -x = 1 + 2 * (-x) by linear_combination e, d]

theorem undo {j : Vec (m + 1)} {w : Mat m} (a : IU k) (b : RC r)
    (q : act k j = act (k * w + 32 * r) (tip m)) :
    ∃ y, RV y ∧ j = act w (tip m) + (32 : ℝ) • y := by
  obtain ⟨z, u, f⟩ := a
  refine ⟨_, (u.mul b).ap (pulse_reg _ 0), ?_⟩
  have p : z * (k * w + 32 * r) = w + 32 * (z * r) := by linear_combination w * f
  rw [← act_one (K := spine m) (v := j), ← f, act_mul, act_comm, q, ← act_mul, p, act_add, act_mul]
  exact congrArg (act w (tip m) + ·) (scaleNat 32 _)

theorem rows (hg : Green g) (ho : (m + 2) % 2 = 1) (hn : 5 < m + 2) :
    ∃ x : Mat m, RC x ∧ key m * x = 1 ∧ ∃ y z, RV y ∧ RV z ∧
      (8 * size m) • topRow g =
      act (up5 (key m) x - 4 * ((m + 2 : ℕ) : Mat m)) (tip m) + (32 : ℝ) • y ∧
      (8 * size m) • back (m + 1) (endRow g) =
      act (dn5 (key m) x) (tip m) + (32 : ℝ) • z := by
  obtain ⟨p⟩ := filter_exists ho (by omega)
  obtain ⟨x, r, s, rx, e, rr, rs, a, b⟩ := p.truncated ho hn
  have u := screen_unit rx e
  have v := (rx.pow 2).sub (rx.pow 3)
  obtain ⟨y, hy, ey⟩ := undo (w := up5 (key m) x - 4 * ((m + 2 : ℕ) : Mat m))
    (j := (8 * size m) • topRow g) u ((((key_reg m).pow 2).mul rs).sub v) (by
      rw [paid_up hg p, b]
      apply congrArg (fun w : Mat m => act w (tip m))
      linear_combination -(up5_mul e))
  obtain ⟨z, hz, ez⟩ := undo (w := dn5 (key m) x)
    (j := (8 * size m) • back (m + 1) (endRow g)) u ((((key_reg m).pow 2).mul rr).sub v) (by
      rw [paid_end hg p, a]
      apply congrArg (fun w : Mat m => act w (tip m))
      linear_combination -(dn5_mul e))
  exact ⟨x, rx, e, y, z, hy, hz, ey, ez⟩

end Fault.Arithmetic.Slice

/- Two periodic sequences on cuts. The first supplies the boundary source, the second inverts the
adjacency plus two modulo four. -/
namespace Fault.Arithmetic.Slice
open Q2 Finset

open Grid
variable {m : ℕ}

def wave (i : ℕ) : ℤ :=
  if i % 4 = 0 then -1 else if i % 4 = 2 then 1 else 0

def band (h i : ℕ) : ℤ :=
  let j := i % 8
  (((if j < 3 then 0 else if j = 3 then 1 else if j = 7 then 3 else 2) : ℤ) +
    ((if j % 2 = 1 then 1 else -1) : ℤ) * j * ((h % 4 : ℕ) : ℤ)) % 4

theorem wave_step (i : ℕ) : wave i + wave (i + 2) = 0 := by
  unfold wave; split_ifs <;> omega

theorem wave_end (h : (m + 2) % 2 = 1) : wave (m + 2) = 0 := by
  unfold wave; split_ifs <;> omega

theorem band_period (h i : ℕ) : band (h % 4) (i % 8) = band h i := by
  simp only [band, Nat.mod_mod]

theorem band_end (h : (m + 2) % 2 = 1) : band ((m + 2) / 2) (m + 2) = 0 := by
  have a : ∀ j : Fin 4, band j.val (2 * j.val + 1) = 0 := by decide +kernel
  rw [← band_period, show (m + 2) % 8 = 2 * ((m + 2) / 2 % 4) + 1 by omega]
  exact a ⟨_, by omega⟩

theorem band_step (h i : ℕ) :
    (4 : ℤ) ∣ band h i + 2 * band h (i + 1) + band h (i + 2) - wave (i + 1) := by
  have a : ∀ h : Fin 4, ∀ i : Fin 8, (4 : ℤ) ∣ band h.val i.val +
      2 * band h.val (i.val + 1) + band h.val (i.val + 2) - wave (i.val + 1) := by decide +kernel
  have b := a ⟨h % 4, by omega⟩ ⟨i % 8, by omega⟩
  simp only [band, wave, Nat.mod_mod] at b ⊢
  rw [show (i % 8 + 1) % 8 = (i + 1) % 8 by omega, show (i % 8 + 2) % 8 = (i + 2) % 8 by omega,
      show (i % 8 + 1) % 4 = (i + 1) % 4 by omega] at b
  exact b

def stencil (m : ℕ) (v : ℕ → ℤ) : Vec (m + 1) := fun i => v (i.val + 1)

theorem neighbors (v : ℕ → ℤ) (h : v (m + 2) = 0) (i : Row m) :
    act (key m) (stencil m v) i =
    (v i.val : ℝ) + v (i.val + 2) - (if i.val = 0 then (v 0 : ℝ) else 0) := by
  change 2 * stencil m v i - line true (stencil m v) i = _
  have l : i = 0 ↔ i.val = 0 := by rw [Fin.ext_iff]; rfl
  have r : i = Fin.last m ↔ i.val = m := by rw [Fin.ext_iff]; rfl
  simp only [line, stencil, Rim.left_val, Rim.right_val, l, r, true_and]
  by_cases a : i.val = 0
  · by_cases b : i.val = m
    · have t : v 2 = 0 := by rw [show 2 = m + 2 by omega, h]
      rw [if_pos a, if_pos b, if_neg (not_lt_of_ge b.ge), a, t]; norm_num; ring
    rw [if_pos a, if_neg b, if_pos (by omega), a]; norm_num; ring
  simp only [if_neg a, show i.val - 1 + 1 = i.val by omega]
  by_cases b : i.val = m
  · rw [if_pos b, if_neg (not_lt_of_ge b.ge), b, h]; push_cast; ring
  rw [if_neg b, if_pos (by omega)]
  ring

end Fault.Arithmetic.Slice

/- Read two inverse-adjacency polynomials directly as periodic sequences. -/
namespace Fault.Arithmetic.Slice
open Q2 Finset

open Grid
variable {m : ℕ} {x : Mat m}

theorem invert_one (h : (m + 2) % 2 = 1) (e : key m * x = 1) :
    act x (tip m) = stencil m wave := by
  have a : act (key m) (stencil m wave) = tip m := by
    ext i
    rw [neighbors wave (wave_end h)]
    have t := congrArg (fun v : ℤ => (v : ℝ)) (wave_step i.val)
    dsimp only at t
    push_cast at t
    simp only [tip, pulse, t, show wave 0 = -1 by decide]
    split <;> norm_num
  rw [← a, ← act_mul, mul_comm, e, act_one]

def mid (x : Mat m) := x^2 - 2 * x^3
abbrev line4 (m) := band ((m + 2) / 2)

theorem lift_band (h : (m + 2) % 2 = 1) :
    ∃ y, RV y ∧ act (key m + 2) (stencil m (line4 m)) =
       stencil m wave + (4 : ℝ) • y := by
  let p (i : Row m) : ℤ := (line4 m i.val + 2 * line4 m (i.val + 1) + line4 m (i.val + 2) -
      wave (i.val + 1)) / 4
  refine ⟨fun i => (p i : ℝ), fun i => Regular.int _ _, ?_⟩
  ext i
  have z : line4 m 0 = 0 := by simp [line4, band]
  have a : 4 * p i = line4 m i.val + 2 * line4 m (i.val + 1) + line4 m (i.val + 2) -
      wave (i.val + 1) := Int.mul_ediv_cancel' (band_step _ _)
  have b := congrArg (fun v : ℤ => (v : ℝ)) a
  dsimp only at b
  push_cast at b
  rw [act_add, act_two, Pi.add_apply, neighbors _ (band_end h)]
  simp only [z, Int.cast_zero, ite_self, Pi.add_apply, Pi.smul_apply, smul_eq_mul, stencil]
  linarith only [b]

theorem invert_two (h : (m + 2) % 2 = 1) (r : RC x) (e : key m * x = 1) :
    ∃ y, RV y ∧ act (mid x) (tip m) = stencil m (line4 m) + (4 : ℝ) • y := by
  obtain ⟨z, u, g⟩ := r.unit
  have t : (z * x) * (key m + 2) = 1 := by rw [mul_assoc, mul_add, mul_comm x (key m), e, mul_comm x,
    mul_comm, g]
  have a : (key m + 2) * mid x = x - 4 * x^3 := by
    unfold mid
    linear_combination (x - 2 * x^2) * e
  obtain ⟨w, v, b⟩ := lift_band h
  have m₀ := (r.pow 3).ap (pulse_reg (m + 1) 0)
  refine ⟨_, (u.mul r).ap ((m₀.add v).neg), ?_⟩
  have l : Function.Injective (act (key m + 2)) := by
    intro a b d
    have k := congrArg (fun v => act (z * x) v) d
    dsimp only at k
    rwa [← act_mul, ← act_mul, t, act_one, act_one] at k
  apply l
  rw [act_add_v, b, act_scale_v, ← act_mul (A := key m + 2) (B := z * x),
      mul_comm (key m + 2) (z * x), t, act_one, ← act_mul, a,
    act_sub, act_mul, act_four, invert_one h e]
  ext i
  simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.neg_apply]
  ring

end Fault.Arithmetic.Slice

/- The same row occurs twice, followed by a second row twice. The integer patterns solve the grid
recurrence modulo four. -/
namespace Fault.Arithmetic.Slice
open Q2 Finset

variable {m : ℕ}

def phase (b : Bool) (j : ℕ) : ℤ :=
  if j % 4 = 0 ∨ j % 4 = 3 then (if b then 1 else 0) else (if b then -2 else -1)

def residue (m : ℕ) (b : Bool) (x j : ℕ) := line4 m x + phase b j * wave x

theorem phase_pair (b : Bool) (j : ℕ) : phase b (j - 1) + phase b (j + 1) = -1 := by
  cases b <;> unfold phase <;> split_ifs <;> omega

theorem cycle_step (b : Bool) (m i j : ℕ) : (4 : ℤ) ∣
    4 * residue m b (i + 1) j - residue m b i j - residue m b (i + 2) j-
    residue m b (i + 1) (j - 1) - residue m b (i + 1) (j + 1) := by
  obtain ⟨k, h⟩ := band_step ((m + 2) / 2) i
  refine ⟨residue m b (i + 1) j - k, ?_⟩
  unfold residue line4
  linear_combination -h - phase b j * wave_step i - wave (i + 1) * phase_pair b j

theorem cycle_end (b : Bool) (h : (m + 2) % 2 = 1) (j : ℕ) :
    residue m b (m + 2) j = 0 := by
  rw [residue, line4, band_end h, wave_end h, mul_zero, add_zero]

theorem cycle_mod (b : Bool) {i j : ℕ} {y a c d : ℝ}
    (h : Modulo 2 2 y (residue m b (i + 1) j)) (p : Modulo 2 2 a (residue m b i j))
    (q : Modulo 2 2 c (residue m b (i + 2) j)) (r : Modulo 2 2 d (residue m b (i + 1) (j - 1))) :
    Modulo 2 2 (4 * y - a - c - d) (residue m b (i + 1) (j + 1)) := by
  have k : Modulo 2 2 4 4 := by simpa using Modulo.int 2 2 4
  exact ((((k.mul h).sub p).sub q).sub r).changeInt (cycle_step b m i j)

end Fault.Arithmetic.Slice

/- Past the second source cut the upper and reflected lower boundary values are regular, with a period
of eight cuts. -/
namespace Fault.Arithmetic.Slice
open Q2 Finset

open Grid
variable {m : ℕ} {g : Field m (m + 1)} {i : Row m}

theorem tip_loss (hi : 2 ≤ i.val) : tip m i = 0 ∧ act (key m) (tip m) i = 0 := by
  have a : tip m i = 0 := by simp [tip, pulse, show i.val ≠ 0 by omega]
  have b : tip m (prev i) = 0 := by
    simp [tip, pulse, Rim.left_val, show i.val - 1 ≠ 0 by omega]
  have c : tip m (next i) = 0 := by
    simp only [tip, pulse, Rim.right_val]; split_ifs <;> first | contradiction | omega | rfl
  refine ⟨a, ?_⟩
  change 2 * tip m i - line true (tip m) i = 0
  simp [line, a, b, c]

theorem eight_at (v : Vec (m + 1)) : act (8 : Mat m) v = (8 : ℝ) • v := scaleNat 8 v

theorem launch (hg : Green g) (ho : (m + 2) % 2 = 1) (hn : 5 < m + 2) (hi : 2 ≤ i.val) :
    Modulo 2 2 (size m * g i 0) (line4 m (i.val + 1)) ∧
    Modulo 2 2 (size m * g i.rev (Fin.rev 0)) (line4 m (i.val + 1) + wave (i.val + 1)) := by
  obtain ⟨x, rx, e, y, z, ry, rz, u, d⟩ := rows hg ho hn
  obtain ⟨v, rv, w⟩ := invert_two ho rx e
  have q : up5 (key m) x = -key m + 4 + 8 * mid x := by unfold up5 mid; ring
  rw [q, act_sub, act_mul (A := 4) (B := ((m + 2 : ℕ) : Mat m)), act_four, scaleNat,
    act_add, act_mul, eight_at, w, act_add, act_neg, act_four] at u
  rw [dn5, q, act_add, act_mul, eight_at, invert_one ho e, act_add, act_mul, eight_at, w, act_add,
    act_neg, act_four] at d
  obtain ⟨a, b⟩ := tip_loss hi
  have h := congrFun u i
  have k := congrFun d i
  simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, a, b, stencil] at h k
  constructor
  · refine ⟨_, (rv i).add (ry i), ?_⟩
    norm_num [topRow] at h ⊢
    linarith only [h]
  refine ⟨_, (rv i).add (rz i), ?_⟩
  rw [Fin.rev_zero]
  change size m * back (m + 1) (endRow g) i = _
  norm_num at k ⊢
  linarith only [k]

end Fault.Arithmetic.Slice

/- Propagate the boundary residues through the upper triangle by exact harmonic recurrence, including
the right wall. -/
namespace Fault.Arithmetic.Slice
open Q2 Finset

open Grid
variable {m : ℕ} {g : Field m (m + 1)} {i : Row m} {j : Axis m}

def toward (b : Bool) (g : Field m (m + 1)) := if b then flipX (flipY g) else g

def plus (a : Field m (m + 1)) (i : Row m) (j : Axis m) :=
  if i = Fin.last m then 0 else size m * a (next i) j

theorem toward_step (hg : Green g) (b : Bool) (h : j.val + 2 ≤ i.val) :
    let a := toward b g
    size m * a i (next j) = 4 * (size m * a i j) - size m * a (prev i) j - plus a i j - size m * a i (prev j) := by
  have p : i ≠ 0 := by rw [Ne, Fin.ext_iff, Fin.val_zero]; omega
  have q : j.rev ≠ 0 := by rw [Ne, Fin.ext_iff, Fin.val_rev, Fin.val_zero]; omega
  have t : rect false (toward b g) i j = 0 := by
    cases b
    · change rect false g i j = 0
      rw [hg]; simp [mass, Ne.symm p]
    change rect false (flipX (flipY g)) i j = 0
    rw [rect_flipX, rect_flipY, hg]
    simp [mass, Ne.symm q]
  dsimp only
  simp only [rect, line, Bool.false_eq_true, false_and, if_false, add_zero, true_and, p] at t
  unfold plus
  by_cases z : i = Fin.last m
  · rw [z, next_last, if_pos rfl] at t ⊢
    linear_combination -(size m) * t
  rw [if_neg z] at t ⊢
  linear_combination -(size m) * t

theorem spread (hg : Green g) (ho : (m + 2) % 2 = 1) (hn : 5 < m + 2) (b : Bool)
    (h : j.val + 2 ≤ i.val) :
    Modulo 2 2 (size m * toward b g i j) (residue m b (i.val + 1) j.val) := by
  induction eqk : j.val using Nat.strong_induction_on generalizing j i with
  | h k ih =>
    rw [← eqk]
    induction j using Fin.cases with
    | zero =>
      have t := launch hg ho hn (i := i) (by omega)
      cases b
      · simpa only [residue, phase, Fin.val_zero, true_or, if_true, Bool.false_eq_true,
          if_false, zero_mul, add_zero] using t.1
      simpa only [residue, phase, Fin.val_zero, true_or, if_true, one_mul] using t.2
    | succ q =>
      let f := toward b g
      let j := q.castSucc
      have e : j.val + 1 = k := by rw [← eqk]; rfl
      have u := ih j.val (by omega) (i := i) (j := j) (by omega) rfl
      have l := ih j.val (by omega) (i := prev i) (j := j) (by rw [Rim.left_val]; omega) rfl
      rw [show (prev i).val + 1 = i.val by rw [Rim.left_val]; omega] at l
      have d := ih (prev j).val (by rw [Rim.left_val]; omega) (i := i) (j := prev j)
        (by rw [Rim.left_val]; omega) rfl
      rw [Rim.left_val] at d
      have r : Modulo 2 2 (plus f i j) (residue m b (i.val + 2) j.val) := by
        unfold plus
        split
        next z => rw [z, Fin.val_last, cycle_end b ho]; exact Modulo.zero _ _
        next z =>
          have w : (next i).val = i.val + 1 := by
            rw [Rim.right_val]
            rw [Fin.ext_iff, Fin.val_last] at z
            split <;> omega
          have a := ih j.val (by omega) (i := next i) (j := j) (by omega) rfl
          rw [w] at a
          exact a
      have z := cycle_mod b u l r d
      rw [← toward_step hg b (by omega : j.val + 2 ≤ i.val), show next j = q.succ from next_cast q] at z
      exact z

end Fault.Arithmetic.Slice

/- A unit third entry on the left forces two congruences modulo four on the right whenever its third
entry is even. -/
namespace Fault.Arithmetic.Slice
open Q2 Finset

variable {x y a c t : ℝ} {r u w : ℤ}

theorem abs_even (h : Modulo 2 2 |a| u) (v : 2 ∣ u) : Modulo 2 2 a u := by
  rcases le_total 0 a with l|l
  · rwa [abs_of_nonneg l] at h
  rw [abs_of_nonpos l] at h
  have q := h.neg
  rw [neg_neg] at q
  exact q.changeInt (by norm_num; omega)

theorem even_abs (h : Modulo 2 2 a u) (v : 2 ∣ u) : Modulo 2 2 |a| u := by
  rcases le_total 0 a with l|l
  · rwa [abs_of_nonneg l]
  rw [abs_of_nonpos l]
  exact h.neg.changeInt (by norm_num; omega)

theorem project_digit (hx : Modulo 2 1 x r) (hy : Modulo 2 1 y 1)
    (ha : Modulo 2 2 a u) (hc : Modulo 2 2 c w) (e : 2 ∣ w)
    (p : |x|= t * |a|) (q : |y|= t * |c|) : 4 ∣ u - r * w := by
  have d : Modulo 2 1 (|x|/|y|) r :=
    (sign_mod hx).cancel2 (sign_mod hy) (sign_mod hy) r (by simp)
  have y₀ := (sign_mod hy).unit_inv.1
  have h : |x|/|y| * |c| = |a| := by
    rw [div_mul_eq_mul_div, div_eq_iff y₀, p, q]
    ring
  have f := even_abs hc e
  obtain ⟨z, rfl⟩ := e
  have k := (d.mul f.divideTwo).twice
  rw [show 2 * (|x|/|y| * (|c|/2)) = |a| by linarith only [h], show 2 * (r * z) = r * (2 * z) by ring] at k
  exact ha.unique (abs_even k (by exact ⟨r * z, by ring⟩))

theorem triplet {α β γ : ℝ} {i j v : ℤ} (x : Modulo 2 2 α i) (y : Modulo 2 2 β j)
    (z : Modulo 2 2 γ v) :
    Modulo 2 2 (α + β + (2 * α - γ)) (i + j + (2 * i - v)) := by
  have q : Modulo 2 2 2 2 := by simpa using Modulo.int 2 2 2
  exact (x.add y).add ((q.mul x).sub z)

end Fault.Arithmetic.Slice
