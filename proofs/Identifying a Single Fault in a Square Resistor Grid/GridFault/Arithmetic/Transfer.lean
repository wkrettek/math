import GridFault.Arithmetic.Integral
import GridFault.Parity.Signals
import Mathlib.Algebra.CharP.Lemmas

/-!
# Fourier support and confinement in positive characteristic

A multiplier passes `Gate` when every active harmonic frequency in the
larger period has base period. This confines the part with denominators
divisible by p and lets us apply a finite calculation to unbounded sizes.
-/

noncomputable section

/- A real harmonic tile that changes sign after a translation vanishes. -/
namespace Fault.Lattice

open Arithmetic Finset

variable {n : ℕ} {f : Tile ℝ}

private theorem peak (hn : 0 < n) (t : Period n f) :
    ∃ i j, ∀ r s, f r s ≤ f i j := by
  let g (p : Fin n × Fin n) := f p.1.val p.2.val
  have h : (univ : Finset (Fin n × Fin n)).Nonempty := ⟨flat hn 0 0, mem_univ _⟩
  obtain ⟨q, _, a⟩ := exists_max_image univ g h
  refine ⟨q.1.val, q.2.val, fun r s => ?_⟩
  rw [← t.reduce r s]
  exact a (flat hn r s) (mem_univ _)

private theorem harmonic_step (hn : 0 < n) (t : Period n f) (h : ∀ i j, force f i j = 0)
    {i j : ℕ} (a : ∀ r s, f r s ≤ f i j) :
    f (i + 1) j = f i j ∧ f i (j + 1) = f i j := by
  let r := i + n - 1
  let s := j + n - 1
  have e := h r s
  have b := a r j
  have c := a (i + 1) j
  have d := a i s
  have g := a i (j + 1)
  rw [force, show r + 1 = i + n by unfold r; omega, show r + 2 = i + 1 + n by unfold r; omega,
    show s + 1 = j + n by unfold s; omega, show s + 2 = j + 1 + n by unfold s; omega] at e
  simp only [t.1, t.2] at e
  constructor <;> linarith only [b, c, d, g, e]

theorem harmonic_zero {x y} (hn : 0 < n) (sig : Signs x y)
    (q : Waves n x y f) (h : ∀ i j, force f i j = 0) :
    ∀ i j, f i j = 0 := by
  have p := q.period sig
  have hp : 0 < 2 * n := by omega
  obtain ⟨i, j, a⟩ := peak hp p
  have e : f i j = 0 := by
    rcases q.anti sig with u | u
    · have w (k) : f (i + k) j = f i j := by
        induction k with
        | zero => rfl
        | succ k ih =>
          rw [← Nat.add_assoc, (harmonic_step hp p h (i := i + k) (j := j)
            (by rw [ih]; exact a)).1, ih]
      linarith only [u i j, w n]
    · have w (k) : f i (j + k) = f i j := by
        induction k with
        | zero => rfl
        | succ k ih =>
          rw [← Nat.add_assoc, (harmonic_step hp p h (i := i) (j := j + k)
            (by rw [ih]; exact a)).2, ih]
      linarith only [u i j, w n]
  intro r s
  rcases q.anti sig with u | u
  · linarith only [a r s, a (r + n) s, e, u r s]
  · linarith only [a r s, a r (s + n), e, u r s]

end Fault.Lattice

/- A pole of order one in the antisymmetric component marks a site. -/
namespace Fault.Lattice

open Arithmetic Finset

variable {p : ℕ} {x y t : ℝ} {d h : ℤ}

def Pole (p : ℕ) (x : ℝ) := Regular p ((p : ℝ) * x) ∧ ¬ Regular p x

theorem Pole.unit (q : Pole p t) (hp : p.Prime) : Regular p ((p : ℝ) * t)⁻¹ := by
  obtain ⟨⟨a, b, hb, e⟩, u⟩ := q
  have pp : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have g : ¬ (p : ℤ) ∣ a := by
    rintro ⟨c, rfl⟩
    apply u
    refine ⟨c, b, hb, mul_left_cancel₀ pp ?_⟩
    rw [mul_left_comm, e, Int.cast_mul, Int.cast_natCast]
  have na : (a : ℝ) ≠ 0 := by
    exact_mod_cast (show a ≠ 0 from fun r => g (r ▸ dvd_zero _))
  have n : p * t ≠ (0 : ℝ) := by
    intro r
    rw [r, mul_zero] at e
    exact na e.symm
  apply Regular.cancel hp g
  rw [← e, mul_inv_cancel_right₀ n]
  exact Regular.int _ _

theorem Pole.seen (q : Pole p t) (hp : p.Prime) (a : Regular p x) (b : Regular p y) :
    Seen p (x / t) (y / t) := by
  have u := q.unit hp
  have k : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have aux (s : ℝ) (h : Regular p s) : Modulo p 1 (s / t) 0 := by
    refine ⟨s * (p * t)⁻¹, h.mul u, ?_⟩
    simp only [Int.cast_zero, zero_add, pow_one, div_eq_mul_inv, mul_inv]
    rw [mul_left_comm, mul_inv_cancel_left₀ k]
  exact ⟨aux x a, aux y b⟩

theorem Pole.transfer (q : Pole p x) {c} (r : Regular p c) (g : Regular p c⁻¹)
    (v : c ≠ 0) (w : Regular p (t - c * x)) : Pole p t := by
  constructor
  · have h := ((Regular.nat p p).mul w).add (r.mul q.1)
    rwa [show (p : ℝ) * (t - c * x) + c * (p * x) = p * t by ring] at h
  · intro e
    have h := g.mul (e.sub w)
    rw [sub_sub_cancel, inv_mul_cancel_left₀ v] at h
    exact q.2 h

theorem regular_transfer {c} (q : Regular p x) (r : Regular p c) (w : Regular p (t - c * x)) :
    Regular p t := by
  simpa using w.add (r.mul q)

theorem denom_ok (hp : p.Prime) (dd : (p : ℤ) ∣ d) (u : ¬ (p : ℤ)^2 ∣ d)
    (hh : (p : ℤ) ∣ h) (e : (d : ℝ) * x = (h : ℝ)) : Regular p x := by
  obtain ⟨b, rfl⟩ := dd
  obtain ⟨a, rfl⟩ := hh
  have z : ¬ (p : ℤ) ∣ b := fun g => u (by rw [sq]; exact mul_dvd_mul (dvd_refl _) g)
  refine ⟨a, b, hp.coprime_iff_not_dvd.mpr (mt Int.natCast_dvd.mpr z), ?_⟩
  simp only [Int.cast_mul, Int.cast_natCast, mul_assoc] at e
  exact mul_left_cancel₀ (by exact_mod_cast hp.ne_zero : (p : ℝ) ≠ 0) e

theorem denom_pole (hp : p.Prime) (dd : (p : ℤ) ∣ d) (u : ¬ (p : ℤ)^2 ∣ d)
    (hh : ¬ (p : ℤ) ∣ h) (e : (d : ℝ) * x = (h : ℝ)) : Pole p x := by
  obtain ⟨b, rfl⟩ := dd
  have z : ¬ (p : ℤ) ∣ b := fun g => u (by rw [sq]; exact mul_dvd_mul (dvd_refl _) g)
  simp only [Int.cast_mul, Int.cast_natCast, mul_assoc] at e
  refine ⟨⟨h, b, hp.coprime_iff_not_dvd.mpr (mt Int.natCast_dvd.mpr z), ?_⟩, ?_⟩
  · rw [mul_left_comm, e]
  · intro q
    have w := ((Regular.int p b).mul q).divides (k := 1) (r := h) (by rw [pow_one, e])
    exact hh (by simpa using w)

end Fault.Lattice

/- A pair of adjacent source rows on the torus. Averaging recovers precisely the smaller drive. -/
namespace Fault.Lattice

open Arithmetic Finset

variable {N n k : ℕ} {x y : ℝ} {f : Tile ℝ}

/-- Written in forward-stencil indices, so the actual stencil center is (i+1,j+1). -/
def pulse (n : ℕ) (x y : ℝ) (i j : ℕ) : ℝ :=
  ((if i = 0 then 1 else 0) - (if i + 2 = n then x else 0)) *
  (if j + 1 = n ∨ j + 2 = n then y else 0) / 2

def Driven (n : ℕ) (x y : ℝ) (f : Tile ℝ) :=
  ∀ i, i < n → ∀ j, j < n → force f i j = pulse n x y i j

theorem Signs.regular (q : Signs x y) (p : ℕ) : Regular p x ∧ Regular p y := by
  have h (t : ℝ) (g : t * t = 1) : Regular p t := by
    have e : (t - 1) * (t + 1) = 0 := by linarith
    rcases mul_eq_zero.mp e with z|z
    · rw [sub_eq_zero.mp z]; exact Regular.one p
    · rw [eq_neg_of_add_eq_zero_left z]; exact (Regular.one p).neg
  exact ⟨h _ q.x2, h _ q.y2⟩

theorem Driven.normal (s : Signs x y) (w : Waves n x y f) (h : Driven n x y f)
    (hn : 0 < n) {p : ℕ} (hp : p.Prime) (l : 2 < p) (i j : ℕ) :
    Regular p (force f i j) := by
  rw [w.lap.reduce i j, h _ (Nat.mod_lt _ hn) _ (Nat.mod_lt _ hn)]
  obtain ⟨rx, ry⟩ := s.regular p
  apply Regular.mul ((rx.pow _).mul (ry.pow _))
  have t : Regular p (2 : ℝ)⁻¹ := by
    have q : ¬ (p : ℤ) ∣ 2 := by exact_mod_cast Nat.not_dvd_of_pos_of_lt (by decide : 0 < 2) l
    simpa using Regular.inv_int hp q
  unfold pulse
  rw [div_eq_mul_inv]
  apply Regular.mul _ t
  apply Regular.mul
  · apply Regular.sub
    · split; exact Regular.one _; exact Regular.zero _
    · split; exact rx; exact Regular.zero _
  · split; exact ry; exact Regular.zero _

private theorem offset (hn : 2 ≤ N) (h : n = N * (2 * k + 1)) (i a : ℕ)
    (l : i < N) (ha : a < 2 * k + 1) :
    i + (2 * N) * a + 2 < 2 * n ∧ (i + (2 * N) * a = 0 ↔ i = 0 ∧ a = 0) ∧
    (a < k → i + (2 * N) * a + 2 < n) ∧ (a = k → i + (2 * N) * a + N = i + n) ∧
    (k < a → n + 2 ≤ i + (2 * N) * a) := by
  subst n
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · nlinarith [Nat.mul_le_mul_left N (show a ≤ 2 * k by omega)]
  · constructor
    · intro e
      have : a = 0 := by nlinarith
      exact ⟨by omega, this⟩
    · rintro ⟨rfl, rfl⟩; simp
  · intro t
    nlinarith [Nat.mul_le_mul_left N (show a + 1 ≤ k from t)]
  · intro t
    rw [t]; ring
  · intro t
    nlinarith [Nat.mul_le_mul_left N (show k + 1 ≤ a from t)]

private theorem layer (hn : 2 ≤ N) (n k : ℕ) (h : n = N * (2 * k + 1)) (v : Waves n x y f)
    (e : Driven n x y f) (i j a b : ℕ) (l : i < N) (r : j < N) (ha : a < 2 * k + 1)
    (hb : b < 2 * k + 1) :
    force f (i + (2 * N) * a) (j + (2 * N) * b) =
      (((if a = 0 then (if i = 0 then 1 else 0) else 0) -
        (if a = k then (if i + 2 = N then x else 0) else 0)) *
        (if b = k then (if j + 1 = N ∨ j + 2 = N then y else 0) else 0)) / 2 := by
  have vx := v.lap
  have ax := offset hn h i a l ha
  have bx := offset hn h j b r hb
  by_cases ca : i + (2 * N) * a < n <;> by_cases cb : j + (2 * N) * b < n
  · rw [e _ ca _ cb]
    unfold pulse
    have m0 : (if i + (2 * N) * a = 0 then (1 : ℝ) else 0) =
        (if a = 0 then (if i = 0 then 1 else 0) else 0) := by split_ifs <;> first | rfl | omega
    have m1 : (if i + (2 * N) * a + 2 = n then x else 0) =
        (if a = k then (if i + 2 = N then x else 0) else 0) := by split_ifs <;> first | rfl | omega
    have m2 : (if j + (2 * N) * b + 1 = n ∨ j + (2 * N) * b + 2 = n then y else 0) =
        (if b = k then (if j + 1 = N ∨ j + 2 = N then y else 0) else 0) := by
      split_ifs <;> first | rfl | omega
    rw [m0, m1, m2]
  · rw [show j + (2 * N) * b = j + (2 * N) * b - n + n by omega, vx.shiftY,
      e _ ca _ (by omega : j + (2 * N) * b - n < n)]
    unfold pulse
    rw [if_neg (by omega : ¬(j + (2 * N) * b - n + 1 = n ∨ j + (2 * N) * b - n + 2 = n)),
      if_neg (by omega : b ≠ k)]
    ring
  · rw [show i + (2 * N) * a = i + (2 * N) * a - n + n by omega, vx.shiftX,
      e _ (by omega : i + (2 * N) * a - n < n) _ cb]
    unfold pulse
    rw [if_neg (by omega : i + (2 * N) * a - n ≠ 0), if_neg (by omega : i + (2 * N) * a - n + 2 ≠ n),
      if_neg (by omega : a ≠ 0), if_neg (by omega : a ≠ k)]
    ring
  · rw [show i + (2 * N) * a = i + (2 * N) * a - n + n by omega,
      show j + (2 * N) * b = j + (2 * N) * b - n + n by omega,
      vx.shiftX, vx.shiftY, e _ (by omega : i + (2 * N) * a - n < n) _ (by omega : j + (2 * N) * b - n < n)]
    unfold pulse
    rw [if_neg (by omega : ¬(j + (2 * N) * b - n + 1 = n ∨ j + (2 * N) * b - n + 2 = n)),
      if_neg (by omega : b ≠ k)]
    ring

theorem project_drive (hn : 2 ≤ N) (v : Waves (N * (2 * k + 1)) x y f) (e : Driven (N * (2 * k + 1)) x y f) :
    Driven N x y (stack (2 * N) (2 * k + 1) f) := by
  intro i hi j hj
  rw [stack_force, stack]
  let u := 2 * k + 1
  let X₀ := if i = 0 then (1 : ℝ) else 0
  let X₁ := if i + 2 = N then x else 0
  let Y := if j + 1 = N ∨ j + 2 = N then y else 0
  have a : k < 2 * k + 1 := by omega
  have b : 0 < 2 * k + 1 := by omega
  calc
    _ = ∑ r ∈ range u, ∑ s ∈ range u,
          ((if r = 0 then X₀ else 0) - (if r = k then X₁ else 0)) *
          (if s = k then Y else 0) / 2 := by
        refine sum_congr rfl fun r hr => sum_congr rfl fun s hs => ?_
        exact layer hn _ _ rfl v e _ _ _ _ hi hj (mem_range.mp hr) (mem_range.mp hs)
    _ = _ := by
        simp only [div_eq_mul_inv, ← mul_sum, ← sum_mul, sum_sub_distrib, sum_ite_eq', mem_range,
          u, if_pos a, if_pos b]
        exact (div_eq_mul_inv _ _).symm

end Fault.Lattice

/- Extracting a nonzero mode of a translated two-dimensional array. -/
namespace Fault.Lattice

open Arithmetic Finset

variable {K : Type} [Field K] {m n a u : ℕ} {x y z : K} {f : Tile K}

def listen (m : ℕ) (x y : K) (f : Tile K) : Tile K := fun i j =>
  tune m x⁻¹ fun r => tune m y⁻¹ fun s => f (i + r) (j + s)

theorem Root.hear_pair (q : Root m z) {i j : ℕ} (e : f i j ≠ 0) :
    ∃ x y, x^m = 1 ∧ y^m = 1 ∧ listen m x y f i j ≠ 0 := by
  obtain ⟨b, hb, b'⟩ := q.hear (fun s => f i (j + s)) e
  obtain ⟨c, hc, c'⟩ := q.hear (fun r => tune m b (fun s => f (i + r) (j + s))) b'
  exact ⟨c⁻¹, b⁻¹, by rw [inv_pow, hc, inv_one], by rw [inv_pow, hb, inv_one],
    by simpa only [listen, inv_inv] using c'⟩

theorem listen_x (hm : 0 < m) (hx : x^m = 1) (q : Period m f) (i j : ℕ) (y : K) :
    listen m x y f (i + 1) j = x * listen m x y f i j := by
  have h : (x⁻¹)^m = 1 := by rw [inv_pow, hx, inv_one]
  have e := tune_next hm h (fun r => tune m y⁻¹ fun s => f (i + r) (j + s))
    (by simp only [q.1, Nat.add_zero])
  simp only [listen, inv_inv, Nat.add_assoc, Nat.add_comm 1] at e ⊢
  exact e

theorem listen_y (hm : 0 < m) (hy : y^m = 1) (q : Period m f) (i j : ℕ) (x : K) :
    listen m x y f i (j + 1) = y * listen m x y f i j := by
  have h : (y⁻¹)^m = 1 := by rw [inv_pow, hy, inv_one]
  have e (r) := tune_next hm h (fun s => f (i + r) (j + s))
    (by simp only [q.2, Nat.add_zero])
  unfold listen
  conv_rhs => unfold tune; rw [mul_sum]
  unfold tune
  refine sum_congr rfl fun i _ => ?_
  rw [mul_left_comm y]
  simp only [inv_inv, tune, Nat.add_assoc, Nat.add_comm 1] at e ⊢
  rw [e]

theorem listen_shift (hm : 0 < m) (hx : x^m = 1) (hy : y^m = 1) (q : Period m f)
    (i j r s : ℕ) :
    listen m x y f (i + r) (j + s) = x^r * y^s * listen m x y f i j := by
  induction r with
  | zero =>
    simp only [Nat.add_zero, pow_zero, one_mul]
    induction s with
    | zero => simp
    | succ s ih => rw [← Nat.add_assoc, listen_y hm hy q, ih, pow_succ', mul_assoc]
  | succ r ih => rw [← Nat.add_assoc, listen_x hm hx q, ih, pow_succ']; ring

private theorem listen_sum {J : Type} (s : Finset J) (g : J → Tile K) (i j : ℕ) :
    listen m x y (fun a b => ∑ t ∈ s, g t a b) i j =
    ∑ t ∈ s, listen m x y (g t) i j := by
  simp only [listen, tune, mul_sum]
  rw [sum_comm (s := s)]
  exact sum_congr rfl fun _ _ => sum_comm

theorem listen_stack (f : Tile K) (i j : ℕ) :
    listen m x y (stack a u f) i j = stack a u (listen m x y f) i j := by
  unfold stack
  rw [listen_sum]
  apply sum_congr rfl
  intro k _
  rw [listen_sum]
  apply sum_congr rfl
  intro l _
  simp only [listen, Nat.add_right_comm i _ (a * k), Nat.add_right_comm j _ (a * l)]

theorem listen_force (f : Tile K) (i j : ℕ) :
    listen m x y (force f) i j = force (listen m x y f) i j := by
  simp only [listen, force, tune, mul_sub, sum_sub_distrib, Nat.add_right_comm i _ 1,
    Nat.add_right_comm j _ 1, Nat.add_right_comm i _ 2, Nat.add_right_comm j _ 2]
  simp only [mul_sum, mul_left_comm _ (4 : K)]

/- Only products of path characters with a specific trace can obstruct reduction. -/

/-- No active resonances outside the base period. -/
def Confined (K : Type) [Field K] (n a : ℕ) :=
  ∀ x y : K, x^(2 * n) = 1 → y^(2 * n) = 1 → (x^n = -1 ∨ y^n = -1) →
    x + x⁻¹ + (y + y⁻¹) = 4 → x^a = 1 ∧ y^a = 1

theorem listen_zero (f : Tile K) (h : ∀ i j, f i j = 0) (m) (x y) (i j) :
    listen m x y f i j = 0 := by simp [listen, tune, h]

theorem Anti.listen (h : Anti n f) (m : ℕ) (x y : K) : Anti n (listen m x y f) := by
  rcases h with h | h
  · left
    intro i j
    have g (s t) := eq_neg_of_add_eq_zero_left (h s t)
    simp only [Lattice.listen, tune, Nat.add_right_comm i n, g, mul_neg, sum_neg_distrib, neg_add_cancel]
  · right
    intro i j
    have g (s t) := eq_neg_of_add_eq_zero_left (h s t)
    simp only [Lattice.listen, tune, Nat.add_right_comm j n, g, mul_neg, sum_neg_distrib, neg_add_cancel]

private theorem resonant (hm : 0 < m) (hx : x^m = 1) (hy : y^m = 1) (q : Period m f)
    {i j : ℕ} (e : listen m x y f i j ≠ 0) (g : ∀ i j, force f i j = 0) :
    x + x⁻¹ + (y + y⁻¹) = 4 := by
  have v := listen_zero _ g m x y i j
  rw [listen_force, force] at v
  simp only [show i + 2 = i + 1 + 1 from rfl, show j + 2 = j + 1 + 1 from rfl, listen_x hm hx q,
    listen_y hm hy q] at v
  have c : (4 * x * y - y - x^2 * y - x - x * y^2) * listen m x y f i j = 0 := by
    rw [← v]; ring
  have w := (mul_eq_zero.mp c).resolve_right e
  have nx := power_unit hm hx
  have ny := power_unit hm hy
  field_simp
  symm
  apply sub_eq_zero.mp
  rw [← w]
  ring

theorem clear_of_confined (q : Root (2 * n) z) (hu : (u : K) ≠ 0) (h : Confined K n a) :
    Clear K n a u := by
  intro f t r g w i j
  by_contra b
  obtain ⟨x, y, hx, hy, e⟩ := q.hear_pair b
  have anti : x^n = -1 ∨ y^n = -1 := by
    rcases r.listen (2 * n) x y with h | h
    · left
      apply mul_right_cancel₀ e
      rw [neg_one_mul]
      have v := h i j
      rw [← Nat.add_zero j] at v
      rw [listen_shift q.mp hx hy t, pow_zero, mul_one, Nat.add_zero] at v
      exact eq_neg_of_add_eq_zero_left v
    · right
      apply mul_right_cancel₀ e
      rw [neg_one_mul]
      have v := h i j
      rw [← Nat.add_zero i] at v
      rw [listen_shift q.mp hx hy t, pow_zero, one_mul, Nat.add_zero] at v
      exact eq_neg_of_add_eq_zero_left v
  obtain ⟨ex, ey⟩ := h x y hx hy anti (resonant q.mp hx hy t e g)
  have v := listen_zero _ w (2 * n) x y i j
  rw [listen_stack] at v
  simp only [stack, listen_shift q.mp hx hy t, pow_mul, ex, ey, one_pow, one_mul,
    sum_const, card_range, nsmul_eq_mul] at v
  exact (mul_ne_zero hu (mul_ne_zero hu e)) v

end Fault.Lattice

/- The image under Frobenius of a root of a quadratic has period at most two. -/
namespace Fault.Lattice

open Arithmetic Finset

variable {K : Type} [Field K]

def Fixed (s : K →+* K) (x : K) := s x = x

theorem quadratic_fix {s : K →+* K} {a b c x : K}
    (ha : Fixed s a) (hb : Fixed s b) (hc : Fixed s c) (d : a ≠ 0 ∨ b ≠ 0)
    (e : a * x^2 + b * x + c = 0) : s (s x) = x := by
  by_cases q : s x = x
  · rw [q, q]
  unfold Fixed at ha hb hc
  have f := congrArg s e
  simp only [map_zero, map_add, map_mul, map_pow, ha, hb, hc] at f
  have w : (s x - x) * (a * (s x + x) + b) = 0 := by
    calc
      _ = a * s x^2 + b * s x + c - (a * x^2 + b * x + c) := by ring
      _ = 0 := by rw [f, e, sub_zero]
  have l := (mul_eq_zero.mp w).resolve_left (sub_ne_zero.mpr q)
  have nz : a ≠ 0 := by
    intro z
    rw [z, zero_mul, zero_add] at l
    exact (d.resolve_left (not_not.mpr z)) l
  have u := congrArg s l
  simp only [map_add, map_mul, map_zero, ha, hb] at u
  have r := mul_left_cancel₀ nz (add_right_cancel (u.trans l.symm))
  rw [add_comm (s x) x] at r
  exact add_right_cancel r

def omegaPair (x : K) := x + x⁻¹

theorem trace_fix {s : K →+* K} {x : K} (nz : x ≠ 0)
    (h : s (s (omegaPair x)) = omegaPair x) : s (s (s (s x))) = x := by
  let u := s.comp s
  have a : Fixed u (1 : K) := map_one _
  have b : Fixed u (-omegaPair x) := by
    unfold Fixed
    rw [map_neg]
    exact congrArg Neg.neg h
  apply quadratic_fix a b a (.inl one_ne_zero)
  rw [omegaPair, neg_mul, add_mul, inv_mul_cancel₀ nz]
  ring

theorem halves {x : K} {a b : ℕ} (h : a.Coprime b) (nz : x ≠ 0) (t : x^(a * b) = 1) :
    ∃ u v : K, u^a = 1 ∧ v^b = 1 ∧ x = u * v := by
  let r := (b : ℤ) * a.gcdB b
  let s := (a : ℤ) * a.gcdA b
  have g : r + s = 1 := by
    unfold r s
    rw [add_comm, ← Nat.gcd_eq_gcd_ab, h.gcd_eq_one, Int.ofNat_one]
  refine ⟨x^r, x^s, ?_, ?_, by rw [← zpow_add₀ nz, g, zpow_one]⟩
  · rw [← zpow_natCast, ← zpow_mul, show r * a = ((a * b : ℕ) : ℤ) * a.gcdB b by
      unfold r; rw [Int.natCast_mul]; ring, zpow_mul, zpow_natCast, t, one_zpow]
  · rw [← zpow_natCast, ← zpow_mul, show s * b = ((a * b : ℕ) : ℤ) * a.gcdA b by
      unfold s; rw [Int.natCast_mul]; ring, zpow_mul, zpow_natCast, t, one_zpow]

end Fault.Lattice

/- Eliminate the first coordinate using the simultaneous inversion of both odd parts. -/
namespace Fault.Lattice

open Arithmetic Finset

variable {K : Type} [Field K] {a b X Y : K}

private theorem other_fixed {σ : K →+* K} {s t r d : K}
    (hs : Fixed σ s) (ht : Fixed σ t) (hr : Fixed σ r) (hd : Fixed σ d)
    (ny : Y ≠ 0) (nr : r ≠ 0) (ns : s ≠ 0 ∨ t ≠ 0)
    (e : d * X = r - s * Y - t * Y⁻¹) (f : d * X⁻¹ = r - t * Y - s * Y⁻¹)
    (nx : X ≠ 0) : σ (σ (σ (σ Y))) = Y := by
  have poly : (s * t) * (omegaPair Y)^2 + (-(r * (s + t))) * omegaPair Y +
      (r^2 + (s - t)^2 - d^2) = 0 := by
    calc
      _ = (r - s * Y - t * Y⁻¹) * (r - t * Y - s * Y⁻¹) - d^2 +
          (s - t)^2 * (1 - Y * Y⁻¹) := by unfold omegaPair; ring
      _ = 0 := by
        rw [← e, ← f, mul_inv_cancel₀ ny, sub_self, mul_zero, add_zero,
          mul_mul_mul_comm, mul_inv_cancel₀ nx, mul_one, ← sq, sub_self]
  have c : s * t ≠ 0 ∨ -(r * (s + t)) ≠ 0 := by
    by_cases g : s = 0
    · right; rw [g, zero_add]; exact neg_ne_zero.mpr (mul_ne_zero nr (ns.resolve_left (not_not.mpr g)))
    by_cases h : t = 0
    · right; rw [h, add_zero]; exact neg_ne_zero.mpr (mul_ne_zero nr g)
    exact .inl (mul_ne_zero g h)
  apply trace_fix (s := σ) ny
  apply quadratic_fix _ _ _ c poly
  all_goals
    unfold Fixed at *
    simp only [map_mul, map_add, map_neg, map_sub, map_pow, hs, ht, hr, hd]

theorem solve_inversions {σ : K →+* K} (ha : Fixed σ a) (hb : Fixed σ b)
    (h4 : (4 : K) ≠ 0) (a4 : a^4 ≠ 1)
    (na : a ≠ 0) (nb : b ≠ 0) (nx : X ≠ 0) (ny : Y ≠ 0)
    (e : omegaPair (a * X) + omegaPair (b * Y) = 4)
    (f : omegaPair (a * X⁻¹) + omegaPair (b * Y⁻¹) = 4) :
    σ (σ (σ (σ X))) = X ∧ σ (σ (σ (σ Y))) = Y := by
  let s := a * b - a⁻¹ * b⁻¹
  let t := a * b⁻¹ - a⁻¹ * b
  let r := 4 * (a - a⁻¹)
  let d := a^2 - (a⁻¹)^2
  have nd : d ≠ 0 := by
    intro g
    apply a4
    have h : a^2 = (a⁻¹)^2 := sub_eq_zero.mp g
    rw [show (4 : ℕ) = 2 + 2 from rfl, pow_add]
    conv_lhs => rhs; rw [h]
    rw [← mul_pow, mul_inv_cancel₀ na, one_pow]
  have nr : r ≠ 0 := by
    apply mul_ne_zero h4
    intro g
    exact nd (sub_eq_zero.mpr (congrArg (fun x => x^2) (sub_eq_zero.mp g)))
  have ns : s ≠ 0 ∨ t ≠ 0 := by
    by_contra! g
    have w : d * b = a * s + a⁻¹ * t := by unfold d s t; ring
    rw [g.1, g.2, mul_zero, mul_zero, add_zero] at w
    exact mul_ne_zero nd nb w
  have hs : Fixed σ s := by unfold s Fixed; rw [map_sub, map_mul, map_mul, map_inv₀, map_inv₀, ha, hb]
  have ht : Fixed σ t := by unfold t Fixed; rw [map_sub, map_mul, map_mul, map_inv₀, map_inv₀, ha, hb]
  have hr : Fixed σ r := by unfold r Fixed; rw [map_mul, map_ofNat, map_sub, map_inv₀, ha]
  have hd : Fixed σ d := by unfold d Fixed; rw [map_sub, map_pow, map_pow, map_inv₀, ha]
  simp only [omegaPair, mul_inv, inv_inv] at e f
  have p : d * X = r - s * Y - t * Y⁻¹ := by
    apply sub_eq_zero.mp
    calc
      _ = a * ((a * X + a⁻¹ * X⁻¹ + (b * Y + b⁻¹ * Y⁻¹)) - 4) -
          a⁻¹ * ((a * X⁻¹ + a⁻¹ * X + (b * Y⁻¹ + b⁻¹ * Y)) - 4) := by unfold s t r d; ring
      _ = 0 := by rw [e, f]; ring
  have q : d * X⁻¹ = r - t * Y - s * Y⁻¹ := by
    apply sub_eq_zero.mp
    calc
      _ = a * ((a * X⁻¹ + a⁻¹ * X + (b * Y⁻¹ + b⁻¹ * Y)) - 4) -
          a⁻¹ * ((a * X + a⁻¹ * X⁻¹ + (b * Y + b⁻¹ * Y⁻¹)) - 4) := by unfold s t r d; ring
      _ = 0 := by rw [e, f]; ring
  have u := other_fixed hs ht hr hd ny nr ns p q nx
  refine ⟨mul_left_cancel₀ nd ?_, u⟩
  have w := congrArg (fun z => σ (σ (σ (σ z)))) p
  unfold Fixed at hs ht hr hd
  simp only [map_mul, map_sub, map_inv₀, hs, ht, hr, hd, u] at w
  exact w.trans p.symm

end Fault.Lattice

/- A numerical sufficient condition for the characteristic-p spectrum at side N u. -/
namespace Fault.Lattice

open Arithmetic Finset

structure Orders (N p u : ℕ) : Prop where
  prime : p.Prime
  large : 4 < p
  factor : 4 ∣ N
  split : (2 * N) ∣ p - 1
  unit : u.Coprime (2 * N)
  thin : u.Coprime (p^4 - 1)
  reflect : ∃ d, u ∣ p^d + 1

variable {K : Type} [Field K] {N p u : ℕ} {a X : K}

theorem one_if_multiple {b c : ℕ} (h : a^b = 1) (q : b ∣ c) : a^c = 1 := by
  obtain ⟨t, rfl⟩ := q
  rw [pow_mul, h, one_pow]

private theorem split_fix [CharP K p] [Fact p.Prime] (g : Orders N p u) (h : a^(2 * N) = 1) :
    Fixed (frobenius K p) a := by
  change a^p = a
  have e := one_if_multiple h g.split
  have r := g.large
  calc
    _ = a^(p - 1 + 1) := by rw [Nat.sub_add_cancel (by omega : 1 ≤ p)]
    _ = a := by rw [pow_succ, e, one_mul]

private theorem high_fix [CharP K p] [Fact p.Prime] (d)
    (h : Fixed (frobenius K p) a) : iterateFrobenius K p d a = a := by
  change a^(p^d) = a
  change a^p = a at h
  induction d with
  | zero => simp
  | succ d ih => rw [pow_succ, pow_mul, ih, h]

private theorem fixed_one [CharP K p] [Fact p.Prime] (g : Orders N p u)
    (h : X^u = 1) (nz : X ≠ 0) (q :
      frobenius K p (frobenius K p (frobenius K p (frobenius K p X))) = X) :
    X = 1 := by
  change (((X^p)^p)^p)^p = X at q
  have w : X^(p^4) = X := by
    rw [show p^4 = p * p * p * p by ring, pow_mul, pow_mul, pow_mul, q]
  have e : X^(p^4 - 1) = 1 := by
    apply mul_right_cancel₀ nz
    rw [← pow_succ, Nat.sub_add_cancel (Nat.one_le_pow 4 p g.prime.pos), w, one_mul]
  have t := pow_gcd_eq_one X h e
  rwa [g.thin.gcd_eq_one, pow_one] at t

private theorem invert [CharP K p] [Fact p.Prime] {d}
    (h : X^u = 1) (k : u ∣ p^d + 1) (nz : X ≠ 0) :
    iterateFrobenius K p d X = X⁻¹ := by
  apply mul_right_cancel₀ nz
  change X^(p^d) * X = _
  rw [← pow_succ, one_if_multiple h k, inv_mul_cancel₀ nz]

private theorem no_fourth (div : 4 ∣ N) (hn : (2 : K) ≠ 0) (e : (a * X)^(N * u) = -1) (q : X^u = 1) :
    a^4 ≠ 1 := by
  intro h
  have u4 : a^(N * u) = 1 := one_if_multiple h (by exact dvd_mul_of_dvd_left div _)
  rw [mul_pow, u4, one_mul, pow_mul', q, one_pow] at e
  exact hn (by rw [show (2 : K) = 1 + 1 by ring, ← sub_neg_eq_add, ← e, sub_self])

theorem Orders.forward [CharP K p] (g : Orders N p u) (l : 0 < u) (x y : K)
    (hx : x^(2 * (N * u)) = 1) (hy : y^(2 * (N * u)) = 1) (w : x^(N * u) = -1)
    (e : omegaPair x + omegaPair y = 4) : x^(2 * N) = 1 ∧ y^(2 * N) = 1 := by
  letI : Fact p.Prime := ⟨g.prime⟩
  have ns : 0 < 2 * N := Nat.pos_of_dvd_of_pos g.split (by have := g.large; omega)
  have nz : 0 < 2 * (N * u) := by rw [← mul_assoc]; exact mul_pos ns l
  have p2 : (2 : K) ≠ 0 := by
    have q : ¬ p ∣ 2 := Nat.not_dvd_of_pos_of_lt (by decide) (by have := g.large; omega)
    exact_mod_cast (show ((2 : ℕ) : K) ≠ 0 from mt (CharP.cast_eq_zero_iff K p 2).mp q)
  have p4 : (4 : K) ≠ 0 := by rw [show (4 : K) = 2 * 2 by ring]; exact mul_ne_zero p2 p2
  have xp := power_unit nz hx
  have yp := power_unit nz hy
  rw [show 2 * (N * u) = (2 * N) * u by ring] at hx hy
  obtain ⟨a, X, ha, hX, rfl⟩ := halves g.unit.symm xp hx
  obtain ⟨b, Y, hb, hY, rfl⟩ := halves g.unit.symm yp hy
  have aa := split_fix g ha
  have bb := split_fix g hb
  have nx := power_unit l hX
  have ny := power_unit l hY
  obtain ⟨d, hd⟩ := g.reflect
  have t := congrArg (iterateFrobenius K p d) e
  simp only [omegaPair, map_add, map_mul, map_inv₀, map_ofNat, high_fix d aa, high_fix d bb,
    invert hX hd nx, invert hY hd ny] at t
  obtain ⟨c, f⟩ := solve_inversions aa bb p4 (no_fourth g.factor p2 w hX)
    (power_unit ns ha) (power_unit ns hb) nx ny e t
  rw [fixed_one g hX nx c, fixed_one g hY ny f, mul_one, mul_one]
  exact ⟨ha, hb⟩

theorem Orders.confined [CharP K p] (g : Orders N p u) (l : 0 < u) :
    Confined K (N * u) (2 * N) := by
  intro x y hx hy h e
  rcases h with h | h
  · exact g.forward l x y hx hy h e
  · exact (g.forward l y x hy hx h ((add_comm _ _).trans e)).symm

end Fault.Lattice

/- Only the small-grid component can have a p in its denominator. -/
namespace Fault.Lattice

open Arithmetic Finset

variable {N u p k : ℕ} {f g : Tile ℝ} {x y : ℝ} {K : Type} [Field K]

def meanScale (u : ℕ) : ℝ := ((u : ℝ)^2)⁻¹

theorem Orders.not_div (h : Orders N p u) : ¬ p ∣ u := by
  intro e
  obtain ⟨d, t⟩ := h.reflect
  have b := dvd_trans e t
  cases d with
  | zero =>
    simp only [pow_zero] at b
    have := h.large
    have := Nat.le_of_dvd (by decide : 0 < 1 + 1) b
    omega
  | succ d =>
    have a : p ∣ p^(d + 1) := by rw [pow_succ]; exact dvd_mul_left _ _
    have r := (Nat.dvd_add_iff_right a).mpr b
    exact h.prime.not_dvd_one r

theorem Orders.pos (h : Orders N p u) : 0 < u :=
  Nat.pos_of_ne_zero (fun e => h.not_div (by rw [e]; exact dvd_zero _))

theorem Orders.odd (h : Orders N p u) : Odd u := by
  have d : u.Coprime 2 := Nat.Coprime.of_dvd_right (dvd_mul_right 2 N) h.unit
  have z := Nat.prime_two.coprime_iff_not_dvd.mp d.symm
  exact Nat.odd_iff.mpr (by omega)

/-- The grid argument requires only oddness, no ramification at p, and
    confinement of the active modes. -/
structure Gate (N p u : ℕ) : Prop where
  prime : p.Prime
  large : 4 < p
  factor : 4 ∣ N
  split : 2 * N ∣ p - 1
  odd : Odd u
  not_div : ¬ p ∣ u
  confined : ∀ {L : Type} [_root_.Field L] [CharP L p], Confined L (N * u) (2 * N)

theorem Orders.gate (h : Orders N p u) : Gate N p u :=
  ⟨h.prime, h.large, h.factor, h.split, h.odd, h.not_div, h.confined h.pos⟩

theorem Gate.room (h : Gate N p u) : 2 ≤ N := by
  have n := Nat.pos_of_dvd_of_pos h.split (by have := h.large; omega)
  have f := h.factor
  omega

theorem Gate.pos (h : Gate N p u) : 0 < u := h.odd.pos

theorem Gate.unit_scale (h : Gate N p u) :
    Regular p (meanScale u) ∧ Regular p (meanScale u)⁻¹ ∧ meanScale u ≠ 0 := by
  have r : Regular p (u : ℝ)⁻¹ := by
    simpa using Regular.inv_int h.prime (mt Int.natCast_dvd_natCast.mp h.not_div)
  have := h.pos
  unfold meanScale
  rw [inv_inv, ← inv_pow]
  exact ⟨r.pow 2, (Regular.nat p u).pow 2, by positivity⟩

theorem force_difference (f g : Tile ℝ) (c : ℝ) (i j) :
    force (fun a b => f a b - c * g a b) i j = force f i j - c * force g i j := by
  unfold force
  ring

theorem drive_unique (hn : 2 ≤ N) (s : Signs x y) (a : Waves N x y f) (b : Waves N x y g)
    (d : Driven N x y f) (e : Driven N x y g) : ∀ i j, f i j = g i j := by
  have openEq (i j) : force f i j = force g i j := by
    have h : i % N < N := Nat.mod_lt _ (by omega)
    have k : j % N < N := Nat.mod_lt _ (by omega)
    rw [a.lap.reduce i j, b.lap.reduce i j, d _ h _ k, e _ h _ k]
  have t := harmonic_zero (by omega) s (a.scaleDiff b 1) (by
    intro i j; rw [force_difference, one_mul, openEq, sub_self])
  simpa only [one_mul, sub_eq_zero] using t

theorem projected (hn : 2 ≤ N) (s : Signs x y) (a : Waves (N * (2 * k + 1)) x y f)
    (b : Waves N x y g) (d : Driven (N * (2 * k + 1)) x y f) (e : Driven N x y g)
    (i j : ℕ) :
    stack (2 * N) (2 * k + 1) (fun r t => f r t - meanScale (2 * k + 1) * g r t) i j = 0 := by
  have q := drive_unique hn s (a.small s) b (project_drive hn a d) e i j
  have w : stack (2 * N) (2 * k + 1) f i j = g i j := q
  have u : ((↑(2 * k + 1) : ℝ)^2) ≠ 0 := by positivity
  rw [stack_diff, w, stack_constant (b.period s), meanScale, inv_mul_cancel_left₀ u, sub_self]

theorem transfer [CharP K p] (q : Gate N p u) (v : Clear K (N * u) (2 * N) u)
    (s : Signs x y) (a : Waves (N * u) x y f) (b : Waves N x y g)
    (d : Driven (N * u) x y f) (e : Driven N x y g)
    (i j : ℕ) : Regular p (f i j - meanScale u * g i j) := by
  have h₁ := q.prime
  have h₂ := q.large
  have hu := q.pos
  have hn := q.room
  have nz := mul_pos (show 0 < N by omega) hu
  have g₀ := q.unit_scale.1
  obtain ⟨k, rfl⟩ := q.odd
  have field := a.scaleDiff (b.stride s k) (meanScale (2 * k + 1))
  apply v.integral h₁ (by omega) (field.period s) (field.anti s) _ (projected hn s a b d e) i j
  intro r t
  rw [force_difference]
  exact (d.normal s a (by omega) h₁ (by omega) _ _).sub
    (g₀.mul (e.normal s b (by omega) h₁ (by omega) _ _))

end Fault.Lattice
