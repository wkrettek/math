import GridFault.Network
import Mathlib.Algebra.Algebra.Subalgebra.Basic
import Mathlib.Algebra.Polynomial.Eval.Algebra

/-!
# Local arithmetic and reflected quarter fields

The parts of a Green column with different reflection signs are called
`H`, `V` and `T`. The two ratios are H/T and V/T. A `Dossier` records the
allowed residues at 2, including the case of cancellation in T.
-/

noncomputable section

/- Arithmetic of rational residues, attached directly to the real-valued currents. -/
namespace Fault.Arithmetic

/-- A real number represented by a fraction with denominator coprime to p. -/
def Regular (p : ℕ) (x : ℝ) : Prop :=
  ∃ a b : ℤ, p.Coprime b.natAbs ∧ (b : ℝ) * x = (a : ℝ)

/-- Residue r modulo p^k. -/
def Modulo (p k : ℕ) (x : ℝ) (r : ℤ) : Prop :=
  ∃ z, Regular p z ∧ x = (r : ℝ) + (p : ℝ)^k * z

variable {p k : ℕ} {x y : ℝ} {r s : ℤ}

theorem Regular.int (p) (r : ℤ) : Regular p (r : ℝ) :=
  ⟨r, 1, by simp, by simp⟩

theorem Regular.nat (p) (n : ℕ) : Regular p (n : ℝ) := by
  simpa using Regular.int p (n : ℤ)

theorem Regular.zero (p) : Regular p 0 := by simpa using Regular.int p 0

theorem Regular.one (p) : Regular p 1 := by simpa using Regular.int p 1

theorem Regular.add (a : Regular p x) (b : Regular p y) : Regular p (x + y) := by
  obtain ⟨u, v, h, e⟩ := a
  obtain ⟨w, z, q, f⟩ := b
  refine ⟨z * u + v * w, v * z, by rw [Int.natAbs_mul]; exact h.mul_right q, ?_⟩
  simp only [Int.cast_add, Int.cast_mul, ← e, ← f]
  ring

theorem Regular.neg (a : Regular p x) : Regular p (-x) := by
  obtain ⟨u, v, h, e⟩ := a
  exact ⟨-u, v, h, by rw [Int.cast_neg, mul_neg, e]⟩

theorem Regular.sub (a : Regular p x) (b : Regular p y) : Regular p (x - y) := by
  rw [sub_eq_add_neg]
  exact a.add b.neg

theorem Regular.mul (a : Regular p x) (b : Regular p y) : Regular p (x * y) := by
  obtain ⟨u, v, h, e⟩ := a
  obtain ⟨w, z, q, f⟩ := b
  exact ⟨u * w, v * z, by rw [Int.natAbs_mul]; exact h.mul_right q,
    by simp only [Int.cast_mul, ← e, ← f]; ring⟩

theorem Regular.pow (a : Regular p x) (j : ℕ) : Regular p (x^j) := by
  induction j with
  | zero => rw [pow_zero]; exact Regular.one _
  | succ j ih => rw [pow_succ]; exact ih.mul a

theorem Regular.divides (h : Regular p x) (e : (p : ℝ)^k * x = (r : ℝ)) :
    (p : ℤ)^k ∣ r := by
  obtain ⟨u, v, hv, t⟩ := h
  have d : (p : ℤ)^k ∣ v * r := by
    refine ⟨u, (show Function.Injective (Int.cast : ℤ → ℝ) from Int.cast_injective) ?_⟩
    simp only [Int.cast_mul, Int.cast_pow, Int.cast_natCast, ← t, ← e]
    ring
  have a := Int.natAbs_dvd_natAbs.mpr d
  simp only [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast] at a
  apply Int.natAbs_dvd_natAbs.mp
  rw [Int.natAbs_pow, Int.natAbs_natCast]
  exact (hv.pow_left k).dvd_of_dvd_mul_left a

theorem Modulo.int (p k) (r : ℤ) : Modulo p k (r : ℝ) r :=
  ⟨0, Regular.zero _, by ring⟩

theorem Modulo.one (p k) : Modulo p k 1 1 := by simpa using Modulo.int p k 1

theorem Modulo.zero (p k) : Modulo p k 0 0 := by simpa using Modulo.int p k 0

theorem Modulo.regular (h : Modulo p k x r) : Regular p x := by
  obtain ⟨u, a, rfl⟩ := h
  exact (Regular.int p r).add (((Regular.nat p p).pow k).mul a)

theorem Modulo.add (h : Modulo p k x r) (f : Modulo p k y s) : Modulo p k (x + y) (r + s) := by
  obtain ⟨u, a, rfl⟩ := h
  obtain ⟨v, b, rfl⟩ := f
  exact ⟨u + v, a.add b, by rw [Int.cast_add]; ring⟩

theorem Modulo.neg (h : Modulo p k x r) : Modulo p k (-x) (-r) := by
  obtain ⟨u, a, rfl⟩ := h
  exact ⟨-u, a.neg, by rw [Int.cast_neg]; ring⟩

theorem Modulo.sub (h : Modulo p k x r) (f : Modulo p k y s) : Modulo p k (x - y) (r - s) := by
  simpa only [sub_eq_add_neg] using h.add f.neg

theorem Modulo.mul (h : Modulo p k x r) (f : Modulo p k y s) : Modulo p k (x * y) (r * s) := by
  have t := f.regular
  obtain ⟨u, a, rfl⟩ := h
  obtain ⟨v, b, e⟩ := f
  exact ⟨u * y + (r : ℝ) * v, (a.mul t).add ((Regular.int _ _).mul b), by rw [Int.cast_mul, e]; ring⟩

theorem Modulo.weaken {j} (h : Modulo p k x r) (l : j ≤ k) : Modulo p j x r := by
  obtain ⟨u, a, rfl⟩ := h
  exact ⟨(p : ℝ)^(k - j) * u, ((Regular.nat _ _).pow _).mul a,
    by rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le l]⟩

theorem Modulo.unique (h : Modulo p k x r) (f : Modulo p k x s) : (p : ℤ)^k ∣ (r - s) := by
  obtain ⟨u, a, e⟩ := h
  obtain ⟨v, b, d⟩ := f
  apply (b.sub a).divides
  rw [Int.cast_sub]
  linarith

end Fault.Arithmetic

/- A small set of 2-adic signatures sufficient for the even side probes. -/
namespace Fault.Arithmetic

def Safe (x y : ℝ) := Modulo 2 2 x 0 ∧ Modulo 2 2 y 0

def Corner (c x y : ℝ) :=
  x = c ∧ 1 < x ∧ |y| = 2 - x ∧ Modulo 2 1 x 1 ∧ Modulo 2 1 y 1

def Plain (c x y : ℝ) := Safe x y ∨ Corner c x y

def Thin (n x y : ℝ) := ∃ z r,
  Modulo 2 4 z r ∧ (r = 6 ∨ r = -6 ∨ r = 7 ∨ r = -7) ∧ y = n * x * z

def Hidden (n x y : ℝ) := Modulo 2 5 x 0 ∧ ∃ w, y = 2 * n * w ∧
  (Modulo 2 2 w 0 ∨ ∃ r, Modulo 2 4 w r ∧ (r = 1 ∨ r = -1 ∨ r = 3 ∨ r = -3))

def Across (x y a b : ℝ) := (y * a = 1 ∨ y * a = -1) ∧ (x - 1) * a = 1 + b

variable {n c x y a b : ℝ}

theorem Modulo.impossible {p k x r s} (h : Modulo p k x r) (f : Modulo p k x s)
    (d : ¬ (p : ℤ)^k ∣ r - s) : False := d (h.unique f)

theorem Modulo.twice_zero {y} (h : Modulo 2 1 x 0) (f : Regular 2 y) :
    Modulo 2 1 (x * y) 0 := by
  obtain ⟨u, a, rfl⟩ := h
  exact ⟨u * y, a.mul f, by simp [mul_assoc]⟩

theorem Modulo.add_two (h : Modulo 2 1 x 1) (e : a = x + 2 ∨ x = a + 2) :
    Modulo 2 1 a 1 := by
  obtain ⟨u, d, f⟩ := h
  rcases e with e | e
  · exact ⟨u + 1, d.add (Regular.one _), by norm_num at *; linarith⟩
  · exact ⟨u - 1, d.sub (Regular.one _), by norm_num at *; linarith⟩

theorem Modulo.sign_false (h : Modulo 2 1 x 0) (e : x = 1 ∨ x = -1) : False := by
  rcases e with rfl | rfl
  · exact h.impossible (Modulo.one _ _) (by decide)
  · exact h.impossible (Modulo.one _ _).neg (by decide)

theorem Plain.parity (h : Plain c x y) :
    ∃ r, Modulo 2 1 x r ∧ Modulo 2 1 y r := by
  rcases h with ⟨e, f⟩ | ⟨_, _, _, e, f⟩
  · exact ⟨0, e.weaken (by decide), f.weaken (by decide)⟩
  · exact ⟨1, e, f⟩

theorem plain_along (h : Plain c x y) (f : Plain c a b) (e : x = a + 2) (d : y = b) : False := by
  subst b
  rcases h with ⟨hx, hy⟩ | ⟨hx, _, _, _, hy⟩ <;> rcases f with ⟨ha, hb⟩ | ⟨ha, _, _, _, hb⟩
  · rw [e] at hx
    have ht : Modulo 2 2 2 2 := by simpa using Modulo.int 2 2 2
    exact hx.impossible (ha.add ht) (by decide)
  · exact hb.impossible (hy.weaken (by decide)) (by decide)
  · exact hy.impossible (hb.weaken (by decide)) (by decide)
  · linarith

theorem plain_across (h : Plain c x y) (f : Plain c a b) (e : Across x y a b) : False := by
  rcases h with ⟨_, hy⟩ | ⟨hx, l, k, _, hy⟩
  · obtain ⟨r, ha, _⟩ := f.parity
    exact ((hy.weaken (j := 1) (by decide)).twice_zero ha.regular).sign_false e.1
  rcases f with ⟨ha, _⟩ | ⟨ha, _, _, _, _⟩
  · exact ((ha.weaken (j := 1) (by decide)).twice_zero hy.regular).sign_false
      (by rw [mul_comm]; exact e.1)
  have g : |y| * a = 1 := by
    rw [show a = x from ha.trans hx.symm, ← abs_of_pos (show 0 < x by linarith),
      ← abs_mul, show x = a from hx.trans ha.symm]
    rcases e.1 with q | q <;> rw [q] <;> norm_num
  rw [show a = x from ha.trans hx.symm, k] at g
  nlinarith [sq_pos_of_pos (sub_pos.mpr l)]

theorem thin_horizontal (hn : Modulo 2 1 n 0) (h : Thin n x y) (f : Plain c a b)
    (e : Across x y a b) : False := by
  obtain ⟨z, r, hz, _, hy⟩ := h
  obtain ⟨_, ha, hb⟩ := f.parity
  have ex : x * a = 1 + b + a := by linarith only [e.2]
  have hg : Regular 2 (x * a) := by
    rw [ex]
    exact ((Regular.one _).add hb.regular).add ha.regular
  have t : Modulo 2 1 (y * a) 0 := by
    rw [hy, show n * x * z * a = n * (x * a * z) by ring]
    exact hn.twice_zero (hg.mul hz.regular)
  exact t.sign_false e.1

theorem thin_vertical (hn : Modulo 2 1 n 0) (h : Plain c x y) (f : Thin n a b)
    (e : Across x y a b) : False := by
  obtain ⟨z, _, hz, _, hb⟩ := f
  obtain ⟨r, hx, hy⟩ := h.parity
  have ha : a ≠ 0 := by
    intro eq
    rcases e.1 with g | g <;> simp [eq] at g
  have ex : (x - 1 - n * z) * a = 1 := by linarith only [e.2, hb]
  have hm := (hx.sub (Modulo.one 2 1)).sub (hn.twice_zero hz.regular)
  rcases e.1 with g | g
  · rw [mul_right_cancel₀ ha (ex.trans g.symm)] at hm
    exact hm.impossible hy (by norm_num)
  · have t : (x - 1 - n * z) = -y := mul_right_cancel₀ ha (by rw [ex, neg_mul, g]; ring)
    rw [t] at hm
    exact hm.impossible hy.neg (by norm_num; omega)

theorem thin_corner (hn : Modulo 2 1 n 0) (h : Thin n x y) (f : Corner c a b)
    (e : x = a + 2 ∨ a = x + 2) (d : y = b) : False := by
  obtain ⟨z, _, hz, _, hy⟩ := h
  obtain ⟨_, _, _, ha, hb⟩ := f
  rw [← d, hy] at hb
  exact hb.impossible ((hn.twice_zero (ha.add_two e).regular).twice_zero hz.regular) (by decide)

private theorem half_shift (f : Modulo 2 5 a 0) (e : x = a + 2 ∨ a = x + 2) :
    Modulo 2 4 (x / 2) 1 ∨ Modulo 2 4 (x / 2) (-1) := by
  obtain ⟨u, d, w⟩ := f
  norm_num at w
  rcases e with e | e
  · exact Or.inl ⟨u, d, by norm_num; linarith⟩
  · exact Or.inr ⟨u, d, by norm_num; linarith⟩

private theorem half_residue {w : ℝ} {r : ℤ}
    (e : r = 6 ∨ r = -6 ∨ r = 7 ∨ r = -7)
    (h : Modulo 2 4 w r ∨ Modulo 2 4 w (-r))
    (f : Modulo 2 2 w 0 ∨ ∃ s, Modulo 2 4 w s ∧ (s = 1 ∨ s = -1 ∨ s = 3 ∨ s = -3)) : False := by
  rcases f with f | ⟨s, f, q⟩
  · rcases h with h | h <;> exact f.impossible (h.weaken (by decide)) (by norm_num; omega)
  · rcases h with h | h <;> exact f.impossible h (by norm_num; omega)

theorem thin_hidden (hn : n ≠ 0) (h : Thin n x y) (f : Hidden n a b)
    (e : x = a + 2 ∨ a = x + 2) (d : y = b) : False := by
  obtain ⟨z, r, hz, hr, hy⟩ := h
  obtain ⟨ha, w, hw, g⟩ := f
  have eq : w = x / 2 * z := mul_left_cancel₀ (mul_ne_zero two_ne_zero hn) (by
    rw [← hw, ← d, hy]; ring)
  apply half_residue hr _ g
  rw [eq]
  rcases half_shift ha e with h | h
  · exact Or.inl (by simpa using h.mul hz)
  · exact Or.inr (by simpa using h.mul hz)

end Fault.Arithmetic

/- Interfaces for the folded even grid. Here m denotes half the side length. -/
namespace Fault.Arithmetic

abbrev Columns := ℕ → ℕ → ℝ

/-- Differences across cuts 1 to m. The ghost column at 0 encodes the drive.
For sign +1 at the middle cut we reflect. For sign −1 that cut vanishes. -/
structure Wire (m : ℕ) (sx sy : ℝ) (F : Columns) : Prop where
  start : ∀ j, j < m → F 0 j = if j = 0 then 1 / 2 else 0
  step : ∀ i, 1 ≤ i → i < m → ∀ j, j < m →
    F (i + 1) j + F (i - 1) j + F i (j - 1) +
      (if j + 1 < m then F i (j + 1) else sy * F i j) = 4 * F i j
  zero : sx = -1 → ∀ j, j < m → F m j = 0
  last : sx = 1 → ∀ j, j < m →
    2 * F (m - 1) j + F m (j - 1) +
      (if j + 1 < m then F m (j + 1) else sy * F m j) = 4 * F m j

structure Quarter (m : ℕ) (H V T : Columns) : Prop where
  h : Wire m 1 1 H
  v : Wire m (-1) (-1) V
  t : Wire m 1 (-1) T
  corner : T 1 0 = 1 / 4 ∧ H 1 0 + V 1 0 = 1 / 2 ∧ 1 / 4 < H 1 0 ∧ 0 < V 1 0
  positive : ∀ i, 1 ≤ i → i ≤ m → ∀ j, j < m → 0 < T i j

def Miss (m i j : ℕ) :=
  i < m ∧ ¬(i + 1 = m ∧ j + 1 = m) ∧
    (i % 32 = 0 ∨ (i % 32 = 1 ∨ i % 32 = 31) ∧ (j % 32 = 0 ∨ j % 32 = 31))

def Dossier (m : ℕ) (n c : ℝ) (i j : ℕ) (x y : ℝ) :=
  (Plain c x y ∧ (Miss m i j → Hidden n x y ∨ Corner c x y)) ∨
    (Thin n x y ∧ i % 4 = 2)

/-- Desired 2-adic conclusion. -/
def Classified (m : ℕ) (H V T : Columns) :=
  ∀ i, 1 ≤ i → i ≤ m → ∀ j, j < m →
    Dossier m (2 * (m : ℝ)) (H 1 0 / T 1 0) i j (H i j / T i j) (V i j / T i j)

/- Two-adic divisibility and small rational residues for the folded grid. -/

variable {x y : ℝ} {r s : ℤ} {k j : ℕ}

theorem q2_coprime (r : ℤ) : Nat.Coprime 2 r.natAbs ↔ r % 2 = 1 := by
  change Nat.gcd 2 r.natAbs = 1 ↔ _
  rw [Nat.gcd_rec]
  rcases (show r.natAbs % 2 = 0 ∨ r.natAbs % 2 = 1 by omega) with a | a
  · rw [a, Nat.gcd_zero_left]
    omega
  · rw [a, Nat.gcd_one_left]
    omega

theorem Regular.div_odd (hx : Regular 2 x) (hr : r % 2 = 1) :
    Regular 2 (x / (r : ℝ)) := by
  obtain ⟨a, b, h, e⟩ := hx
  have ne : (r : ℝ) ≠ 0 := Int.cast_ne_zero.mpr (by omega)
  refine ⟨a, b * r, ?_, ?_⟩
  · rw [Int.natAbs_mul]; exact h.mul_right ((q2_coprime _).mpr hr)
  rw [Int.cast_mul, ← e]
  field_simp; ring

theorem Modulo.changeInt (hx : Modulo 2 k x r) (h : (2 : ℤ)^k ∣ r - s) :
    Modulo 2 k x s := by
  obtain ⟨t, a, e⟩ := hx
  obtain ⟨d, hd⟩ := h
  have he : (r : ℝ) - (s : ℝ) = 2^k * (d : ℝ) := by
    simpa using congrArg (fun z : ℤ => (z : ℝ)) hd
  refine ⟨t + d, a.add (Regular.int _ d), ?_⟩
  rw [e]; norm_num; linarith

theorem Modulo.unit_inv (hx : Modulo 2 1 x 1) : x ≠ 0 ∧ Regular 2 x⁻¹ := by
  obtain ⟨u, ⟨a, b, h, e⟩, d⟩ := hx
  have hb : b % 2 = 1 := (q2_coprime _).mp h
  have hy : (b : ℝ) * x = ((b + 2 * a : ℤ) : ℝ) := by
    rw [d]; norm_num; linarith
  have hz : (((b + 2 * a : ℤ) : ℝ)) ≠ 0 := Int.cast_ne_zero.mpr (by omega)
  have nx : x ≠ 0 := fun h => hz (by rw [← hy, h, mul_zero])
  refine ⟨nx, b, b + 2 * a, (q2_coprime _).mpr (by omega), ?_⟩
  rw [← hy, mul_assoc, mul_inv_cancel₀ nx, mul_one]

theorem Regular.two_or_unit (hx : Regular 2 x) :
    Modulo 2 1 x 0 ∨ Modulo 2 1 x 1 := by
  obtain ⟨a, b, h, e⟩ := hx
  have hb := (q2_coprime _).mp h
  have ne : (b : ℝ) ≠ 0 := Int.cast_ne_zero.mpr (by omega)
  have f : ∀ i : ℤ, (2 : ℤ) ∣ a - b * i → Modulo 2 1 x i := by
    intro i hi
    obtain ⟨d, hd⟩ := hi
    have he : (a : ℝ) - b * (i : ℝ) = 2 * (d : ℝ) := by
      simpa using congrArg (fun z : ℤ => (z : ℝ)) hd
    refine ⟨d / (b : ℝ), (Regular.int 2 d).div_odd hb, ?_⟩
    norm_num
    field_simp
    linarith
  by_cases ha : a % 2 = 0
  · exact Or.inl (f 0 (by simp; omega))
  exact Or.inr (f 1 (by simp; omega))

theorem Modulo.divideTwo (hx : Modulo 2 (k + 1) x (2 * r)) :
    Modulo 2 k (x / 2) r := by
  obtain ⟨u, h, e⟩ := hx
  refine ⟨u, h, ?_⟩
  rw [e, pow_succ]
  norm_num
  ring

theorem Modulo.twice (hx : Modulo 2 k x r) : Modulo 2 (k + 1) (2 * x) (2 * r) := by
  obtain ⟨u, h, e⟩ := hx
  refine ⟨u, h, ?_⟩
  rw [e, pow_succ]
  norm_num
  ring

theorem Modulo.ofRegular (h : Regular 2 x) (k : ℕ) : Modulo 2 k (2^k * x) 0 :=
  ⟨x, h, by simp⟩

theorem Modulo.div_regular (hx : Modulo 2 k x 0) : Regular 2 (x / 2^k) := by
  obtain ⟨u, h, e⟩ := hx
  simpa [e] using h

theorem Modulo.cancel2 (hx : Modulo 2 k x r)
    (hy : Modulo 2 k y s) (hs : Modulo 2 1 y 1)
    (l : ℤ) (d : (2 : ℤ)^k ∣ r - l * s) : Modulo 2 k (x / y) l := by
  obtain ⟨ne, b⟩ := hs.unit_inv
  have h : Modulo 2 k (x - (l : ℝ) * y) 0 :=
    (hx.sub ((Modulo.int _ _ l).mul hy)).changeInt (by simpa)
  obtain ⟨u, a, e⟩ := h
  refine ⟨u * y⁻¹, a.mul b, ?_⟩
  rw [Int.cast_zero, zero_add] at e
  rw [div_eq_mul_inv, ← mul_assoc, ← e]; ring_nf
  simp [mul_assoc, ne]

theorem Modulo.odd (hx : Modulo 2 (k + 1) x r) (h : r % 2 = 1) : Modulo 2 1 x 1 :=
  (hx.weaken (show 1 ≤ k + 1 by omega)).changeInt (by simp; omega)

/-- If the first k+1 bits do not vanish, division by x costs at most k bits. -/
theorem Regular.inv_bound (hx : Regular 2 x) (h : ¬Modulo 2 (k + 1) x 0) :
    Regular 2 (2^k / x) := by
  induction k generalizing x with
  | zero =>
    simpa using ((hx.two_or_unit.resolve_left h).unit_inv.2)
  | succ k ih =>
    rcases hx.two_or_unit with hz|ho
    · have f : Regular 2 (x / 2) := by simpa using hz.div_regular
      have g : ¬ Modulo 2 (k + 1) (x / 2) 0 := by
        intro a
        exact h (by simpa [show 2 * (x / 2) = x by ring] using a.twice)
      have b := ih f g
      convert b using 1
      rw [div_div_eq_mul_div, pow_succ]
    · simpa [div_eq_mul_inv] using ((Regular.nat 2 2).pow (k + 1)).mul ho.unit_inv.2

end Fault.Arithmetic

/- Integral operators on real columns and elimination of a unit matrix. -/
namespace Fault.Arithmetic.Q2

abbrev Vec (m : ℕ) := Fin m → ℝ
abbrev Op (m : ℕ) := Module.End ℝ (Vec m)
variable {m : ℕ} {v w : Vec m} {A B : Op m} {a : ℝ}

def RV (v : Vec m) := ∀ j : Fin m, Regular 2 (v j)
def RO (A : Op m) := ∀ ⦃v : Vec m⦄, RV v → RV (A v)

theorem RV.zero : RV (0 : Vec m) := fun _ => Regular.zero _

theorem RV.add (h : RV v) (k : RV w) : RV (v + w) := fun i => (h i).add (k i)

theorem RV.sub (h : RV v) (k : RV w) : RV (v - w) := fun i => (h i).sub (k i)

theorem RV.neg (h : RV v) : RV (-v) := fun i => (h i).neg

theorem RV.scale (ha : Regular 2 a) (h : RV v) : RV (a • v) := fun i => ha.mul (h i)

theorem RO.zero : RO (0 : Op m) := fun _ _ => RV.zero

theorem RO.one : RO (1 : Op m) := fun _ h => h

theorem RO.add (h : RO A) (k : RO B) : RO (A + B) := fun _ t => (h t).add (k t)

theorem RO.sub (h : RO A) (k : RO B) : RO (A - B) := fun _ t => (h t).sub (k t)

theorem RO.neg (h : RO A) : RO (-A) := fun _ t => (h t).neg

theorem RO.mul (h : RO A) (k : RO B) : RO (A * B) := fun _ t => h (k t)

theorem RO.scale (ha : Regular 2 a) (h : RO A) : RO (a • A) :=
  fun _ t => (h t).scale ha

theorem RO.pow (h : RO A) (k : ℕ) : RO (A^k) := by
  induction k with
  | zero => simpa using (RO.one : RO (1 : Op m))
  | succ k ih => rw [pow_succ]; exact ih.mul h

def unitVec (i : Fin m) : Vec m := fun j => if j = i then 1 else 0

theorem rv_unitVec (i : Fin m) : RV (unitVec i) := by
  intro j
  unfold unitVec
  split <;> [exact Regular.one _; exact Regular.zero _]

def clearAt (i : Fin m) : Op m where
  toFun v := v - (v i) • unitVec i
  map_add' x y := by
    simp only [Pi.add_apply, add_smul]
    simp only [add_sub_add_comm]
  map_smul' a v := by
    simp [smul_sub, smul_smul]

theorem clearAt_apply (i : Fin m) (v : Vec m) :
    clearAt i v = v - (v i) • unitVec i := rfl

theorem ro_clearAt (i : Fin m) : RO (clearAt i) :=
  fun _ h => h.sub ((rv_unitVec i).scale (h i))

private def schur (i : Fin m) (A : Op m) (c : ℝ) : Op m where
  toFun v := clearAt i (A v - (c * (A v i)) • A (unitVec i))
  map_add' x y := by
    simp only [map_add, Pi.add_apply, mul_add, add_smul, map_sub]
    simp only [add_sub_add_comm]
  map_smul' a v := by
    simp only [map_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, smul_sub, smul_smul,
      map_sub, mul_left_comm c a]

private theorem eliminate (s : Finset (Fin m)) (h : RO A)
    (hv : ∀ i, i ∉ s → v i = 0) (e : RV (v + (2 : ℝ) • A v)) : RV v := by
  induction s using Finset.induction_on generalizing v A with
  | empty =>
    have z : v = 0 := funext fun i => hv i (by simp)
    rw [z]; exact RV.zero
  | @insert i s hi ih =>
    let u := unitVec i
    have hu : RV u := rv_unitVec i
    let d := (1 + 2 * A u i)⁻¹
    have hd : (1 + 2 * A u i) ≠ 0 ∧ Regular 2 d :=
      Modulo.unit_inv ⟨_, h hu i, by norm_num⟩
    have de : d * (1 + 2 * A u i) = 1 := inv_mul_cancel₀ hd.1
    have hr : Regular 2 (2 * d) := (show Regular 2 2 by simpa using Regular.nat 2 2).mul hd.2
    let y := clearAt i v
    have hy : ∀ j, j ∉ s → y j = 0 := by
      intro j hj
      by_cases ji : j = i
      · simp [y, clearAt_apply, unitVec, ji]
      · simp [y, clearAt_apply, unitVec, ji, hv j (by simp [ji, hj])]
    let b := v + (2 : ℝ) • A v
    have yid : y = v - (v i) • u := rfl
    have y0 : y i = 0 := by simp [y, clearAt_apply, unitVec]
    have rel : v i = d * b i - 2 * d * (A y i) := by
      simp only [b, yid, Pi.add_apply, Pi.smul_apply, map_sub, map_smul, Pi.sub_apply, smul_eq_mul]
      have dx := congrArg (fun z : ℝ => v i * z) de
      dsimp at dx; linarith
    have after : y + (2 : ℝ) • schur i A (2 * d) y =
        clearAt i (b - (2 * (d * b i)) • A u) := by
      change y + (2 : ℝ) • clearAt i (A y - (2 * d * A y i) • A u) = _
      rw [← map_smul]
      change clearAt i v + _ = _
      rw [← map_add]
      congr 1
      have ey : A y = A v - (v i) • A u := by rw [yid, map_sub, map_smul]
      have ez : d * b i = v i + 2 * d * A y i := by linarith
      rw [ez, ey]
      change _ = v + (2 : ℝ) • A v - _
      ext j
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      ring
    have hs : RO (schur i A (2 * d)) := fun _ hx => ro_clearAt i
      ((h hx).sub ((h hu).scale (hr.mul (h hx i))))
    have ry : RV y := by
      apply ih hs hy
      rw [after]
      apply ro_clearAt
      have hb : RV b := e
      exact hb.sub ((h hu).scale (by rw [← mul_assoc]; exact hr.mul (hb i)))
    have vi : Regular 2 (v i) := by rw [rel]; exact (hd.2.mul (e i)).sub (hr.mul (h ry i))
    have yv : v = y + (v i) • u := by rw [yid, sub_add_cancel]
    exact yv.symm ▸ ry.add (hu.scale vi)

/-- Odd pivots suffice, without a determinant, completion or spectral argument. -/
theorem RO.solve (h : RO A) (e : RV (v + (2 : ℝ) • A v)) : RV v :=
  eliminate Finset.univ h (by simp) e

end Fault.Arithmetic.Q2

namespace Fault.Arithmetic.Q2

variable {m : ℕ} {v : Vec m} {A : Op m}

def bump (A : Op m) : Op m := 1 + (2 : ℝ) • A

theorem bump_apply (A : Op m) (v : Vec m) : bump A v = v + (2 : ℝ) • A v := rfl

theorem bump_inj (h : RO A) : Function.Injective (bump A) := by
  intro v w e
  have ew : bump A (v - w) = 0 := by rw [map_sub, e, sub_self]
  ext i
  by_contra f
  let c := (2 * ((v - w) i))⁻¹
  have ne : (v - w) i ≠ 0 := sub_ne_zero.mpr f
  have x : RV (c • (v - w)) := by
    apply h.solve
    change RV (bump A (c • (v - w)))
    rw [map_smul, ew, smul_zero]
    exact RV.zero
  have a := x i
  have b : (2 : ℝ)^1 * ((c • (v - w)) i) = ((1 : ℤ) : ℝ) := by
    simp only [Pi.smul_apply, smul_eq_mul, c]
    norm_num
    field_simp [sub_ne_zero.mpr f]
    ring
  exact (by decide : ¬ (2 : ℤ)^1 ∣ 1) (a.divides b)

private def reduced (A : Op m) (i : Fin m) (d : ℝ) : Op m where
  toFun v := A v - (2 * d * (A v i)) • A (unitVec i)
  map_add' x y := by simp [add_smul, mul_add, add_sub_add_comm]
  map_smul' a v := by
    simp only [map_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, smul_sub, smul_smul,
      mul_left_comm (2 * d) a]

private theorem augment (s : Finset (Fin m)) (h : RO A) (b : Vec m) :
    ∃ v : Vec m, (∀ i, i ∉ s → v i = 0) ∧ (∀ i ∈ s, bump A v i = b i) := by
  induction s using Finset.induction_on generalizing b A with
  | empty => exact ⟨0, by simp⟩
  | @insert i s hi ih =>
    let u := unitVec i
    have hu : RV u := rv_unitVec i
    let d := (1 + 2 * A u i)⁻¹
    have hd : (1 + 2 * A u i) ≠ 0 ∧ Regular 2 d :=
      Modulo.unit_inv ⟨_, h hu i, by norm_num⟩
    have de : d * (1 + 2 * A u i) = 1 := inv_mul_cancel₀ hd.1
    have hr : Regular 2 (2 * d) := (show Regular 2 2 by simpa using Regular.nat 2 2).mul hd.2
    have hs : RO (reduced A i d) := fun _ hx =>
      (h hx).sub ((h hu).scale (hr.mul (h hx i)))
    obtain ⟨v, hv, ev⟩ := ih hs (b - (2 * d * b i) • A u)
    let t := d * (b i - 2 * A v i)
    refine ⟨v + t • u, ?_, ?_⟩
    · intro j hj
      have ji : j ≠ i := by intro e; simp [e] at hj
      simp [hv j (by simp at hj; exact hj.2), u, unitVec, ji]
    intro j hj
    simp only [bump_apply, Pi.add_apply, map_add, map_smul, Pi.smul_apply, smul_eq_mul]
    rcases Finset.mem_insert.mp hj with rfl|k
    · have t1 : t * (1 + 2 * A u j) = b j - 2 * A v j := by
        dsimp [t]
        rw [mul_right_comm, de, one_mul]
      have u1 : u j = 1 := by simp [u, unitVec]
      rw [hv j hi, u1]
      linarith
    have ji : j ≠ i := by intro e; exact hi (e ▸ k)
    have u0 : u j = 0 := by simp [u, unitVec, ji]
    have eq := ev j k
    change (v + (2 : ℝ) • (A v - (2 * d * (A v i)) • A u)) j =
      (b - (2 * d * b i) • A u) j at eq
    simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul] at eq
    rw [u0]
    dsimp [t]
    linarith

theorem bump_bij (h : RO A) : Function.Bijective (bump A) := by
  refine ⟨bump_inj h, ?_⟩
  intro b
  obtain ⟨v, _, e⟩ := augment Finset.univ h b
  exact ⟨v, funext fun i => e i (Finset.mem_univ i)⟩

theorem RO.exists_inverse (h : RO A) :
    ∃ B : Op m, RO B ∧ bump A * B = 1 ∧ B * bump A = 1 := by
  let E := LinearEquiv.ofBijective (bump A) (bump_bij h)
  let B : Op m := E.symm.toLinearMap
  have e : ∀ x, bump A (B x) = x := fun x => E.apply_symm_apply x
  refine ⟨B, ?_, LinearMap.ext e, LinearMap.ext fun x => E.symm_apply_apply x⟩
  intro v hv
  apply h.solve
  change RV (bump A (B v))
  rw [e]; exact hv

end Fault.Arithmetic.Q2
