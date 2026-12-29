import GridFault.Geometry.Edge
import GridFault.Readings
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Data.Int.GCD
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Primitive integer labels, weights and the maximum–sum test

Each primitive triple records integer coordinates on a current ray and
a positive scale. A south wire can match another region only if its
largest coordinate equals the sum at the rival site. See `even_peak`.
-/

noncomputable section

/- Rationality from the real uniqueness theorem. A pole of arbitrary depth suffices for the ratio test. -/
namespace Fault.Lattice.High
open Grid

variable {m p : ℕ} {f : Grid.Field m (m + 1)} {x y t : ℝ}

theorem rational_green (h : Green f) (i : Row m) (j : Axis m) : ∃ r : ℚ, (r : ℝ) = f i j := by
  let a := Algebra.linearMap ℚ ℝ
  have hi : Function.Injective a := by
    intro x y e
    change (x : ℝ) = (y : ℝ) at e
    exact_mod_cast e
  obtain ⟨g, c⟩ := a.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hi)
  let b := a.comp g
  have o : b 1 = 1 := by
    have t := DFunLike.congr_fun c 1
    change g ((1 : ℚ) : ℝ) = (1 : ℚ) at t
    rw [Rat.cast_one] at t
    change (g 1 : ℝ) = 1
    rw [t, Rat.cast_one]
  let u : Grid.Field m (m + 1) := fun i j => b (f i j)
  have q (i : Row m) (j : Axis m) : rect false u i j = rect false f i j := by
    have t := congrArg b (h i j)
    rw [h i j]
    simpa only [rect, line, u, map_add, map_sub, mass, apply_ite b, map_zero, o] using t
  have v : u = f := rect_unique q
  exact ⟨g (f i j), congrFun (congrFun v i) j⟩

end Fault.Lattice.High

/- A positive multiple of a primitive integer triple. We record a Bézout
identity so equality of rays can be used as equality of integer labels. -/
namespace Fault

structure PrimitiveRay (x y z : ℝ) where
  step : ℝ
  pos : 0 < step
  a : ℤ
  b : ℤ
  c : ℤ
  first : x = step * a
  second : y = step * b
  third : z = step * c
  unit : ∃ i j k : ℤ, a * i + b * j + c * k = 1

namespace PrimitiveRay

variable {x y z t : ℝ}

theorem from_integers (a b c : ℤ) (hc : c ≠ 0) (ht : 0 < t) :
    Nonempty (PrimitiveRay (t * a) (t * b) (t * c)) := by
  let g := (a.gcd b : ℤ)
  let d := (g.gcd c : ℤ)
  have h : 0 < d := Int.natCast_pos.mpr (Int.gcd_pos_of_ne_zero_right _ hc)
  have v : (d : ℝ) > 0 := by exact_mod_cast h
  have gd : d ∣ g := Int.gcd_dvd_left
  obtain ⟨u, hu⟩ := gd.trans (show g ∣ a from Int.gcd_dvd_left)
  obtain ⟨w, hw⟩ := gd.trans (show g ∣ b from Int.gcd_dvd_right)
  obtain ⟨r, hr⟩ := (show d ∣ c from Int.gcd_dvd_right)
  refine ⟨⟨t * d, mul_pos ht v, u, w, r, ?_, ?_, ?_, ?_⟩⟩
  · rw [hu, Int.cast_mul, mul_assoc]
  · rw [hw, Int.cast_mul, mul_assoc]
  · rw [hr, Int.cast_mul, mul_assoc]
  · refine ⟨a.gcdA b * g.gcdA c, a.gcdB b * g.gcdA c, g.gcdB c, ?_⟩
    apply mul_left_cancel₀ h.ne'
    calc
      _ = (d * u * a.gcdA b + d * w * a.gcdB b) * g.gcdA c + d * r * g.gcdB c := by ring
      _ = d * 1 := by
        rw [← hu, ← hw, ← hr, ← Int.gcd_eq_gcd_ab, ← show g = (a.gcd b : ℤ) from rfl,
          ← Int.gcd_eq_gcd_ab, mul_one]

theorem from_rationals (a b c : ℚ) (hz : (c : ℝ) ≠ 0) :
    Nonempty (PrimitiveRay a b c) := by
  have A : 0 < (a.den : ℝ) := by exact_mod_cast a.den_pos
  have B : 0 < (b.den : ℝ) := by exact_mod_cast b.den_pos
  have C : 0 < (c.den : ℝ) := by exact_mod_cast c.den_pos
  have h : c.num ≠ 0 := by
    intro e
    rw [Rat.cast_def, e, Int.cast_zero, zero_div] at hz
    contradiction
  let d : ℝ := 1 / ((a.den : ℝ) * b.den * c.den)
  have hd : 0 < d := by unfold d; positivity
  have hc : c.num * a.den * b.den ≠ (0 : ℤ) := by
    have u := a.den_pos
    have w := b.den_pos
    positivity
  have e := from_integers (a.num * b.den * c.den) (b.num * a.den * c.den) _ hc hd
  have p : (a : ℝ) = d * ((a.num * b.den * c.den : ℤ) : ℝ) := by
    simp only [Rat.cast_def, d, Int.cast_mul, Int.cast_natCast]
    field_simp
    ring
  have q : (b : ℝ) = d * ((b.num * a.den * c.den : ℤ) : ℝ) := by
    simp only [Rat.cast_def, d, Int.cast_mul, Int.cast_natCast]
    field_simp
    ring
  have w : (c : ℝ) = d * ((c.num * a.den * b.den : ℤ) : ℝ) := by
    simp only [Rat.cast_def, d, Int.cast_mul, Int.cast_natCast]
    field_simp
    ring
  rw [p, q, w]
  exact e

end PrimitiveRay
end Fault

/- Integer changes of the three current coordinates preserve the positive
step if the inverse change is also integral. -/
namespace Fault.PrimitiveRay
variable {x y z a b c d t : ℝ}

theorem lower (p : PrimitiveRay x y z) (hd : 0 < d)
    {u v w : ℤ} (ex : x = d * u) (ey : y = d * v) (ez : z = d * w) : d ≤ p.step := by
  obtain ⟨i, j, k, h⟩ := p.unit
  have e : (p.a : ℝ) * i + (p.b : ℝ) * j + (p.c : ℝ) * k = 1 := by exact_mod_cast h
  let l : ℤ := u * i + v * j + w * k
  have q : d * (l : ℝ) = p.step := by
    calc
      d * (l : ℝ) = x * i + y * j + z * k := by
        simp only [l, Int.cast_add, Int.cast_mul, ex, ey, ez]; ring
      _ = p.step * ((p.a : ℝ) * i + (p.b : ℝ) * j + (p.c : ℝ) * k) := by
        simp only [p.first, p.second, p.third]; ring
      _ = p.step := by rw [e, mul_one]
  have h₁ : 0 < (l : ℝ) := pos_of_mul_pos_right (by rw [q]; exact p.pos) hd.le
  have h₂ : 0 < l := by exact_mod_cast h₁
  have h₃ : (1 : ℝ) ≤ l := by exact_mod_cast (show (1 : ℤ) ≤ l by omega)
  exact (le_mul_of_one_le_right hd.le h₃).trans_eq q

theorem same (p : PrimitiveRay x y z) (q : PrimitiveRay a b c) (ht : 0 < t)
    (h : x = t * a) (k : y = t * b) (l : z = t * c) :
    p.step = t * q.step ∧ p.a = q.a ∧ p.b = q.b ∧ p.c = q.c := by
  have e : p.step = t * q.step := by
    apply le_antisymm
    · apply (div_le_iff₀' ht).mp
      exact q.lower (div_pos p.pos ht)
        (u := p.a) (v := p.b) (w := p.c)
        (by rw [div_mul_eq_mul_div, ← p.first, h, mul_div_cancel_left₀ _ ht.ne'])
        (by rw [div_mul_eq_mul_div, ← p.second, k, mul_div_cancel_left₀ _ ht.ne'])
        (by rw [div_mul_eq_mul_div, ← p.third, l, mul_div_cancel_left₀ _ ht.ne'])
    · exact p.lower (mul_pos ht q.pos)
        (u := q.a) (v := q.b) (w := q.c)
        (by simp only [h, q.first, mul_assoc]) (by simp only [k, q.second, mul_assoc])
        (by simp only [l, q.third, mul_assoc])
  simp only [p.first, q.first, ← mul_assoc, ← e] at h
  simp only [p.second, q.second, ← mul_assoc, ← e] at k
  simp only [p.third, q.third, ← mul_assoc, ← e] at l
  exact ⟨e, Int.cast_injective (mul_left_cancel₀ p.pos.ne' h),
    Int.cast_injective (mul_left_cancel₀ p.pos.ne' k),
    Int.cast_injective (mul_left_cancel₀ p.pos.ne' l)⟩

def up (p : PrimitiveRay x y z) : PrimitiveRay x y (z + x + y) :=
  ⟨p.step, p.pos, p.a, p.b, p.c + p.a + p.b, p.first, p.second,
    by simp only [p.first, p.second, p.third]; push_cast; ring, by
      obtain ⟨i, j, k, w⟩ := p.unit
      exact ⟨i - k, j - k, k, by linarith⟩⟩

def left (p : PrimitiveRay x y z) : PrimitiveRay (z + x + y) z x :=
  ⟨p.step, p.pos, p.c + p.a + p.b, p.c, p.a, p.up.third, p.third, p.first, by
    obtain ⟨i, j, k, w⟩ := p.unit
    exact ⟨j, k - j, i - j, by linarith⟩⟩

def swap (p : PrimitiveRay x y z) : PrimitiveRay y x z :=
  ⟨p.step, p.pos, p.b, p.a, p.c, p.second, p.first, p.third, by
    obtain ⟨i, j, k, w⟩ := p.unit
    exact ⟨j, i, k, by linarith⟩⟩

end Fault.PrimitiveRay

/- All three possible coordinate changes have integer inverses. There is
therefore no unknown scalar left on the primitive integer coordinates. -/
namespace Fault.Grid

open Region

variable {m : ℕ} {f : Field m (m + 1)} {s u : Site m} {t : ℝ}

abbrev Label (f : Field m (m + 1)) (s : Site m) :=
  PrimitiveRay (X f s) (Y f s) (Z f s)

theorem Green.labels (g : Green f) (s : Site m) : Nonempty (Label f s) := by
  obtain ⟨a, ha⟩ := Lattice.High.rational_green g s.i s.j
  obtain ⟨b, hb⟩ := Lattice.High.rational_green g s.i.rev s.j
  obtain ⟨c, hc⟩ := Lattice.High.rational_green g s.i s.j.rev
  obtain ⟨d, hd⟩ := Lattice.High.rational_green g s.i.rev s.j.rev
  have w : ((c + d : ℚ) : ℝ) = Z f s := by rw [Rat.cast_add, hc, hd]; rfl
  have p : 0 < Z f s := g.bottom_pos _ _
  have e := PrimitiveRay.from_rationals (a - c) (b - d) (c + d) (w.trans_ne p.ne')
  rw [w, Rat.cast_sub, Rat.cast_sub, ha, hb, hc, hd] at e
  exact e

/-- Any competing explanation must induce one of these three exact integer equalities. -/
theorem Green.integer_match (g : Green f) (p : Label f s) (q : Label f u)
    {r : Region} (hr : r ≠ south) (ht : 0 < t)
    (e : Match3 (locate south s) (locate r u) t) :
    p.step = t * q.step ∧
    ((r = north ∧ p.a = q.a ∧ p.b = q.b ∧ p.c = q.c + q.a + q.b) ∨
     (r = west ∧ p.a = q.c + q.a + q.b ∧ p.b = q.c ∧ p.c = q.a) ∨
     (r = east ∧ p.a = q.c ∧ p.b = q.c + q.a + q.b ∧ p.c = q.a)) := by
  cases r with
  | south => exact (hr rfl).elim
  | north =>
    simp only [Match3, g.table, pattern] at e
    have w := p.same q.up ht e.2.1 e.2.2 e.1
    exact ⟨w.1, .inl ⟨rfl, w.2⟩⟩
  | west =>
    simp only [Match3, g.table, pattern] at e
    have w := p.same q.left ht e.2.1 e.2.2 e.1
    exact ⟨w.1, .inr (.inl ⟨rfl, w.2⟩)⟩
  | east =>
    simp only [Match3, g.table, pattern] at e
    have w := p.same q.left.swap ht e.2.1 e.2.2 e.1
    exact ⟨w.1, .inr (.inr ⟨rfl, w.2⟩)⟩

end Fault.Grid

/- If a primitive triple is congruent to (a,a,-a) modulo d, every
competing annotation fails that congruence unless d divides two. -/
namespace Fault
namespace PrimitiveRay

variable {x y z : ℝ} {d : ℤ}

def marked (p : PrimitiveRay x y z) (d : ℤ) := d ∣ p.a - p.b ∧ d ∣ p.a + p.c

theorem marked.two {p : PrimitiveRay x y z} (a : p.marked d) (b : d ∣ 2 * p.a) : d ∣ 2 := by
  have v : d ∣ 2 * p.b := by
    convert dvd_sub b (dvd_mul_of_dvd_right a.1 2) using 1
    ring
  have w : d ∣ 2 * p.c := by
    convert dvd_sub (dvd_mul_of_dvd_right a.2 2) b using 1
    ring
  obtain ⟨i, j, k, h⟩ := p.unit
  convert dvd_add (dvd_add (dvd_mul_of_dvd_left b i) (dvd_mul_of_dvd_left v j))
    (dvd_mul_of_dvd_left w k) using 1
  linarith

end PrimitiveRay
namespace Grid
open Region

variable {m : ℕ} {f : Field m (m + 1)} {s u : Site m} {t : ℝ} {r : Region}

theorem Green.common_factor (g : Green f) {p : Label f s} {q : Label f u}
    (hr : r ≠ south) (ht : 0 < t) (e : Match3 (locate south s) (locate r u) t)
    {d : ℤ} (a : p.marked d) (b : q.marked d) : d ∣ 2 := by
  apply b.two
  rcases (g.integer_match p q hr ht e).2 with ⟨_, x, _, z⟩|⟨_, x, y, _⟩|⟨_, x, y, _⟩
  · convert dvd_add (dvd_sub a.2 b.2) b.1 using 1
    rw [x, z]
    ring
  · convert dvd_add a.1 b.1 using 1
    rw [x, y]
    ring
  · convert dvd_sub b.1 a.1 using 1
    rw [x, y]
    ring

end Grid
end Fault

/- A putative lower wire has a strictly larger primitive sum. This
excludes every comparison between a site and its own reflection. -/
namespace Fault.Grid
open Region

variable {m : ℕ} {f : Field m (m + 1)} {s u : Site m} {t : ℝ} {r : Region}

def Mirrors (s u : Site m) := s.j = u.j ∧ (s.i = u.i ∨ s.i = u.i.rev)

theorem Green.label_pos (g : Green f) (p : Label f s) : 0 < p.a ∧ 0 < p.b ∧ 0 < p.c := by
  have w (v : ℤ) (h : 0 < p.step * v) : 0 < v := by
    exact_mod_cast pos_of_mul_pos_right h p.pos.le
  exact ⟨w _ (p.first ▸ (show 0 < X f s from g.side_pos _ s.upper)),
    w _ (p.second ▸ (show 0 < Y f s from g.side_pos _ s.upper)),
    w _ (p.third ▸ (show 0 < Z f s from g.bottom_pos ..))⟩

theorem Green.total_lt (g : Green f) (p : Label f s) (q : Label f u)
    (hr : r ≠ south) (ht : 0 < t) (e : Match3 (locate south s) (locate r u) t) :
    q.a + q.b + q.c < p.a + p.b + p.c := by
  obtain ⟨a, b, c⟩ := g.label_pos q
  rcases (g.integer_match p q hr ht e).2 with ⟨_, x, y, z⟩|⟨_, x, y, z⟩|⟨_, x, y, z⟩ <;> omega

theorem Green.no_mirror (g : Green f) (hr : r ≠ south) (ht : 0 < t)
    (e : Match3 (locate south s) (locate r u) t) : ¬ Mirrors s u := by
  obtain ⟨p⟩ := g.labels s
  obtain ⟨q⟩ := g.labels u
  have h := g.total_lt p q hr ht e
  rintro ⟨j, i|i⟩
  · obtain ⟨_, a, b, c⟩ := p.same q (show (0 : ℝ) < 1 by norm_num)
      (by simp only [X, j, i, one_mul])
      (by simp only [Y, j, i, one_mul])
      (by simp only [Z, j, i, one_mul])
    omega
  · obtain ⟨_, a, b, c⟩ := p.same q.swap (show (0 : ℝ) < 1 by norm_num)
      (by simp only [X, Y, j, i, one_mul])
      (by simp only [X, Y, j, i, one_mul, Fin.rev_rev])
      (by simp only [Z, j, i, one_mul, bottom_rev])
    change p.a = q.b at a
    change p.b = q.a at b
    change p.c = q.c at c
    omega

end Fault.Grid

/- One modulus is enough. The weight of a primitive site can be taken
to be the modulus divided by its gcd with the two signed sums below. -/
namespace Fault
namespace PrimitiveRay

variable {x y z : ℝ} {d w : ℤ}

def weight (p : PrimitiveRay x y z) (d w : ℤ) :=
  d ∣ w * (p.a - p.b) ∧ d ∣ w * (p.a + p.c)

def key (p : PrimitiveRay x y z) : ℤ := Int.gcd (p.a - p.b) (p.a + p.c)

theorem key_marked (p : PrimitiveRay x y z) : p.marked p.key :=
  ⟨Int.gcd_dvd_left, Int.gcd_dvd_right⟩

theorem weighted_gcd {a b c d : ℤ} (h : d ∣ c * a) (k : d ∣ c * b) :
    d ∣ c * (a.gcd b : ℤ) := by
  rw [Int.gcd_eq_gcd_ab, mul_add, ← mul_assoc, ← mul_assoc]
  exact dvd_add (dvd_mul_of_dvd_left h _) (dvd_mul_of_dvd_left k _)

theorem weight_key {p : PrimitiveRay x y z} (h : p.weight d w) : d ∣ w * p.key :=
  weighted_gcd h.1 h.2

end PrimitiveRay

end Fault

/- Integer labels for the displaced drive. The rationality statement
also applies to any other pair of vertices on the undamaged grid. -/
namespace Fault.Grid
open Region

variable {m : ℕ}

theorem rational_flow (p : Port (Node m)) (e : Edge m) :
    ∃ q : ℚ, (q : ℝ) = flow p e := by
  let a := Algebra.linearMap ℚ ℝ
  have hi : Function.Injective a := by
    intro x y h
    change (x : ℝ) = (y : ℝ) at h
    exact_mod_cast h
  obtain ⟨g, c⟩ := a.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hi)
  let b := a.comp g
  have o : b 1 = 1 := by
    have t := DFunLike.congr_fun c 1
    change g ((1 : ℚ) : ℝ) = (1 : ℚ) at t
    rw [Rat.cast_one] at t
    change (g 1 : ℝ) = 1
    rw [t, Rat.cast_one]
  have left (q : Port (Node m)) (i : Row m) (j : Axis m) :
      ∃ u : ℚ, (u : ℝ) = flow q (.inl (i, j)) := by
    let f := hor (unit q)
    let v : Field m (m + 1) := fun i j => b (f i j)
    refine ⟨g (f i j), (formula q v ?_ i j).symm⟩
    intro x y
    have t : rect false v x y = b (rect false f x y) := by
      simp only [rect, line, v, map_add, map_sub, apply_ite b, map_zero]
    rw [t, h_difference, (balance _ _).mp (unit_spec q), (balance _ _).mp (unit_spec q)]
    simp only [supply, push, map_sub, apply_ite b, o, map_zero]
    ring
  rcases e with ⟨i, j⟩ | ⟨i, j⟩
  · exact left p i j
  · rw [flow_transpose]
    exact left _ i j

theorem rational_magnitude (p : Port (Node m)) (e : Edge m) :
    ∃ q : ℚ, (q : ℝ) = |flow p e| := by
  obtain ⟨q, h⟩ := rational_flow p e
  exact ⟨|q|, by rw [Rat.cast_abs, h]⟩

abbrev OddLabel (e : Edge m) :=
  PrimitiveRay (magnitude e north) (magnitude e west) (extra e)

theorem odd_labels (hm : 0 < m) (e : Edge m) : Nonempty (OddLabel e) := by
  have z : extra e ≠ 0 := by
    apply abs_ne_zero.mpr
    rcases e with ⟨i, j⟩ | ⟨i, j⟩
    · by_cases h : i = 0 ∧ j = 0
      · rw [h.1, h.2]
        exact (shifted_first m).ne
      · exact (shifted_horizontal hm i j (by tauto)).ne'
    · exact (shifted_vertical m i j).ne'
  obtain ⟨a, u⟩ := rational_magnitude (sides m north) e
  obtain ⟨b, v⟩ := rational_magnitude (sides m west) e
  obtain ⟨c, w⟩ := rational_magnitude (displaced m) e
  have h := PrimitiveRay.from_rationals a b c (w.trans_ne z)
  rw [u, v, w] at h
  exact h

theorem MatchShift.integer {e f : Edge m} {t : ℝ} (h : MatchShift e f t)
    (ht : 0 < t) (p : OddLabel e) (q : OddLabel f) :
    p.step = t * q.step ∧ p.a = q.a ∧ p.b = q.b ∧ p.c = q.c :=
  p.same q ht h.1 h.2.1 h.2.2

end Fault.Grid

/- For an even square, form primitive (X,Y,Z) on the upper half.
An ambiguity requires the largest coordinate of one such triple to be
the sum of another. The two values are invariant under reflection. -/
namespace Fault.PrimitiveRay
variable {x y z : ℝ}

def peak (p : PrimitiveRay x y z) := max (max p.a p.b) p.c
def total (p : PrimitiveRay x y z) := p.a + p.b + p.c

end Fault.PrimitiveRay
namespace Fault.Grid
open Region PrimitiveRay

variable {m : ℕ} {f : Field m (m + 1)} {s u : Site m} {t : ℝ} {r : Region}

theorem Green.peak_total (g : Green f) (p : Label f s) (q : Label f u)
    (hr : r ≠ south) (ht : 0 < t) (e : Match3 (locate south s) (locate r u) t) :
    p.peak = q.total ∧ p.total < 2 * p.peak := by
  obtain ⟨a, b, c⟩ := g.label_pos q
  unfold PrimitiveRay.peak PrimitiveRay.total
  rcases (g.integer_match p q hr ht e).2 with ⟨_, x, y, z⟩|⟨_, x, y, z⟩|⟨_, x, y, z⟩ <;> omega

theorem even_peak (he : (m + 2) % 2 = 0) (g : Green f)
    (l : ∀ s, Label f s)
    (test : ∀ s u, ¬Mirrors s u → (l s).total < 2 * (l s).peak → (l s).peak ≠ (l u).total) :
    Claim m := by
  apply (even_reduction he).mpr
  intro r s u t hr ht e
  obtain ⟨h, z⟩ := g.peak_total (l s) (l u) hr ht e
  exact test s u (g.no_mirror hr ht e) z h

theorem Green.weighted_multiple (g : Green f) {p : Label f s} {q : Label f u}
    {d w v L : ℤ} (hr : r ≠ south) (ht : 0 < t)
    (e : Match3 (locate south s) (locate r u) t)
    (a : p.weight d w) (b : q.weight d v) (x : w ∣ L) (y : v ∣ L) : d ∣ 2 * L := by
    have j : d ∣ L * (p.key.gcd q.key : ℤ) := weighted_gcd
      ((weight_key a).trans (mul_dvd_mul_right x _)) ((weight_key b).trans (mul_dvd_mul_right y _))
    have z {s : Site m} (p' : Label f s) {l : ℤ} (h : l ∣ p'.key) : p'.marked l :=
      ⟨h.trans p'.key_marked.1, h.trans p'.key_marked.2⟩
    rw [mul_comm]
    exact j.trans (mul_dvd_mul_left _ (g.common_factor hr ht e (z p Int.gcd_dvd_left)
      (z q Int.gcd_dvd_right)))

end Fault.Grid
