import GridFault.Parity.Path

/-!
# Low-order coefficients with controlled denominators
-/

noncomputable section

namespace Fault.Arithmetic.Q2

theorem odd_square {k : ℕ} (h : k % 2 = 1) :
    ∃ a : ℝ, Regular 2 a ∧ (k : ℝ)^2 = 1 + 8 * a := by
  rcases (show ∃ d, k = 4 * d + 1 ∨ k = 4 * d + 3 from ⟨k / 4, by omega⟩) with ⟨d, rfl | rfl⟩
  · refine ⟨(d * (2 * d + 1) : ℕ), Regular.nat _ _, ?_⟩
    push_cast; ring
  · refine ⟨(d * (2 * d + 3) + 1 : ℕ), Regular.nat _ _, ?_⟩
    push_cast; ring

theorem α_even {k : ℕ} (h : k % 2 = 0) : Modulo 2 2 (α k 1) 2 := by
  obtain ⟨d, rfl⟩ : 2 ∣ k := Nat.dvd_of_mod_eq_zero h
  have a := (regular2.mul (((Regular.nat 2 d).pow 2).sub (.one _))).div_odd
    (r := 3) (by decide)
  refine ⟨_, a, ?_⟩
  rw [α_one]; norm_num; ring

theorem α_odd {k : ℕ} (h : k % 2 = 1) :
    ∃ y w : ℝ, Regular 2 y ∧ Regular 2 w ∧ α k 1 = 16 * y ∧ α k 2 = 16 * y + 32 * w := by
  obtain ⟨a, ha, e⟩ := odd_square h
  have w := (ha.mul ((ha.sub (.one _)).mul (regular2.pow 2))).div_odd
    (r := 15) (by decide)
  refine ⟨_, _, ha.div_odd (r := 3) (by decide), w, ?_, ?_⟩
  · rw [α_one, e]; norm_num; ring
  · rw [α_two, e]; norm_num; ring

theorem prod_more {k l : ℕ} {p : ℝ}
    (h : ∃ u, Regular 2 u ∧ coeffProd k l = p * u) (r : ℕ) (b : l ≤ r) :
    ∃ u, Regular 2 u ∧ coeffProd k r = p * u := by
  induction r, b using Nat.le_induction with
  | base => exact h
  | succ r _ ih =>
    obtain ⟨u, a, e⟩ := ih
    refine ⟨_, (((Regular.nat 2 k).pow 2).sub
      (((Regular.nat 2 r).add (.one _)).pow 2)).mul a, ?_⟩
    rw [coeffProd, e]; ring

theorem α_four (k r : ℕ) (b : 2 ≤ r) :
    ∃ u, Regular 2 u ∧ α k r = 4 * u := by
  have q : ∃ u, Regular 2 u ∧ coeffProd k 2 = 4 * u := by
    rcases (show k % 2 = 0 ∨ k % 2 = 1 by omega) with h|h
    · obtain ⟨d, rfl⟩ : 2 ∣ k := Nat.dvd_of_mod_eq_zero h
      refine ⟨_, (((Regular.nat 2 d).pow 2).sub (.one _)).mul
        (((regular2.mul (Regular.nat 2 d)).pow 2).sub (.one _)), ?_⟩
      norm_num [coeffProd]; ring
    · obtain ⟨a, ha, e⟩ := odd_square h
      refine ⟨_, (regular2.mul ha).mul (((Regular.nat 2 k).pow 2).sub (regular2.pow 2)), ?_⟩
      norm_num [coeffProd]; rw [e]; ring
  obtain ⟨u, a, e⟩ := prod_more q r b
  refine ⟨_, (γ_reg (2 * r)).mul a, ?_⟩
  rw [α, e]; ring

theorem α_six {k : ℕ} (h : k % 2 = 1) (r : ℕ) (b : 3 ≤ r) :
    ∃ u, Regular 2 u ∧ α k r = 64 * u := by
  obtain ⟨a, ha, e⟩ := odd_square h
  have q : ∃ u, Regular 2 u ∧ coeffProd k 3 = 64 * u := by
    refine ⟨_, ((ha.sub (.one _)).mul ha).mul
      (((Regular.nat 2 k).pow 2).sub (regular2.pow 2)), ?_⟩
    norm_num [coeffProd]; rw [e]; ring
  obtain ⟨u, c, f⟩ := prod_more q r b
  refine ⟨_, (γ_reg (2 * r)).mul c, ?_⟩
  rw [α, f]; ring

/- The expansion at trace two divides by a cut width before truncation.
   This is important for cut widths divisible by arbitrarily high powers of two. -/

theorem α_step (k r : ℕ) :
    ((r : ℝ) + 1) * (4 * r + 6) * α k (r + 1) = 4 * ((k : ℝ)^2 - ((r : ℝ) + 1)^2) * α k r := by
  rw [α, α, coeffProd, γ, γ, show 2 * (r + 1) = 2 * r + 1 + 1 by omega,
    Nat.factorial_succ (2 * r + 1 + 1), Nat.factorial_succ (2 * r + 1), pow_succ, pow_succ]
  push_cast
  field_simp
  ring

variable {R : Type*} [CommRing R]

theorem P_two (k : ℕ) : P (2 : R) k = (k : R) := by
  induction k using twoStep with
  | z => simp
  | s => simp
  | h k a b => rw [P2, a, b]; push_cast; ring

theorem jval_two (k r : ℕ) : (4 * (r : R) + 6) * jval (2 : R) k (r + 1) =
    ((k : R)^2 - ((r : R) + 1)^2) * jval (2 : R) k r := by
  have h := jval_ode (2 : R) k r
  calc
    _ = ((2 : R)^2 - 4) * jval 2 k (r + 2) + (4 * (r : R) + 6) * jval 2 k (r + 1) := by ring
    _ = _ := by rw [h]; ring

variable [Algebra ℝ R]

theorem alg_cancel {z : ℝ} (hz : z ≠ 0) {x y : R}
    (h : algebraMap ℝ R z * x = algebraMap ℝ R z * y) : x = y := by
  have a := congrArg (fun w => algebraMap ℝ R z⁻¹ * w) h
  simpa only [← mul_assoc, ← map_mul, inv_mul_cancel₀ hz, map_one, one_mul] using a

theorem twice_cancel {x y : R} (h : 2 * x = 2 * y) : x = y :=
  alg_cancel (z := 2) (by norm_num) (by simpa only [map_ofNat] using h)

theorem nat_cancel {z : ℕ} (hz : 0 < z) {x y : R}
    (h : (z : R) * x = (z : R) * y) : x = y :=
  alg_cancel (z := (z : ℝ)) (by positivity) (by simpa only [map_natCast] using h)

theorem facI_step (r : ℕ) : ((r : R) + 1) * facI R (r + 1) = facI R r := by
  have h : ((r : ℝ) + 1) * (((r + 1).factorial : ℝ)⁻¹) = (r.factorial : ℝ)⁻¹ := by
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, mul_inv,
      ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
  simpa only [map_mul, map_add, map_natCast, map_one, facI] using congrArg (algebraMap ℝ R) h

theorem at_two (k r : ℕ) :
    facI R r * jval 2 k r * 4^r = (k : R) * algebraMap ℝ R (α k r) := by
  induction r with
  | zero => simp [α_zero, P_two, facI]
  | succ r ih =>
    have a := congrArg (algebraMap ℝ R) (α_step k r)
    simp only [map_mul, map_add, map_pow, map_sub, map_natCast, map_one, map_ofNat] at a
    apply alg_cancel (z := ((r : ℝ) + 1) * (4 * r + 6)) (by positivity)
    simp only [map_mul, map_add, map_natCast, map_one, map_ofNat]
    calc
      _ = (((r : R) + 1) * facI R (r + 1)) * ((4 * (r : R) + 6) * jval 2 k (r + 1)) * (4^r * 4) := by
        rw [pow_succ]; ring
      _ = 4 * ((k : R)^2 - ((r : R) + 1)^2) * (facI R r * jval 2 k r * 4^r) := by
        rw [facI_step, jval_two]; ring
      _ = (k : R) * (4 * ((k : R)^2 - ((r : R) + 1)^2) * algebraMap ℝ R (α k r)) := by rw [ih]; ring
      _ = _ := by rw [← a]; ring

theorem expand (x y : R) (e : x^2 - 4 = 4 * y) (k : ℕ) :
    P x (2 * k) = (k : R) * x * ∑ r ∈ Finset.range k, algebraMap ℝ R (α k r) * y^r := by
  rw [Pdouble, show x^2 - 2 = 2 + 4 * y by rw [← e]; ring, shiftP, Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro r _
  rw [mul_pow, ← mul_assoc _ (4^r), at_two]
  ring

end Fault.Arithmetic.Q2

/- Small powers of 2/K and their divisibility properties. -/
namespace Fault.Arithmetic.Q2

variable {m : ℕ} {L : Op m} {x y : Cen L}

theorem RC.lit (n : ℕ) [n.AtLeastTwo] : RC (OfNat.ofNat n : Cen L) := by
  simpa only [Nat.cast_ofNat] using (RC.nat (K := L) (OfNat.ofNat n))

/-- Prove regularity of integral polynomials from regularity of the variables. -/
scoped macro "regular_poly" : tactic =>
  `(tactic| with_reducible repeat' first
    | apply RC.add
    | apply RC.mul
    | apply RC.sub
    | apply RC.pow
    | apply RC.neg
    | exact RC.one
    | exact RC.zero
    | exact RC.lit _
    | exact RC.nat _
    | assumption)

theorem RC.chebP (h : RC x) (n : ℕ) : RC (P x n) := by
  induction n using twoStep with
  | z => exact RC.zero
  | s => exact RC.one
  | h n a b => rw [P2]; exact (h.mul b).sub a

theorem RC.chebQ (h : RC x) (n : ℕ) : RC (Q x n) := by
  induction n using twoStep with
  | z => exact RC.lit 2
  | s => exact h
  | h n a b => rw [Q2step]; exact (h.mul b).sub a

theorem Q_factor (h : RC x) (n : ℕ) :
    ∃ a, RC a ∧ Q x n = 2 + (x - 2) * a := by
  induction n using twoStep with
  | z => exact ⟨0, RC.zero, by simp⟩
  | s => exact ⟨1, RC.one, by simp⟩
  | h n a b =>
    obtain ⟨u, hu, e⟩ := a
    obtain ⟨v, hv, f⟩ := b
    refine ⟨_, ((RC.lit 2).add (h.mul hv)).sub hu, ?_⟩
    rw [Q2step, e, f]; ring

theorem Km_power (h : 8 ∣ m) (hp : 1 ≤ m) :
    ∃ u v, RC u ∧ RC v ∧ (2 : Cen (path m (-1))) = 2 * Km m * u + Km m^8 * v := by
  obtain ⟨n, rfl⟩ := h
  let x := Km (8 * n)
  have r : RC x := Km_reg _
  have e : Q x (8 * n) = 0 := Km_zero hp
  conv_lhs at e => arg 2; rw [show 8 * n = 2 * (2 * (2 * n)) by omega]
  rw [Qdouble, Qdouble, Qdouble] at e
  obtain ⟨b, hb, f⟩ := Q_factor (((((r.pow 2).sub (RC.lit 2)).pow 2).sub
    (RC.lit 2)).pow 2 |>.sub (RC.lit 2)) n
  refine ⟨_, _, ((((RC.lit 8).mul r).sub ((RC.lit 10).mul (r.pow 3))).add
    ((RC.lit 4).mul (r.pow 5))).mul hb, hb.neg, ?_⟩
  rw [f] at e
  calc
    _ = 2 - (2 + ((((x^2 - 2)^2 - 2)^2 - 2) - 2) * b) := by rw [e, sub_zero]
    _ = _ := by ring

def half (R : Type*) [CommRing R] [Algebra ℝ R] : R := algebraMap ℝ R (1 / 2)

theorem half_eq {R : Type*} [CommRing R] [Algebra ℝ R] : 2 * half R = 1 := by
  unfold half
  rw [← map_ofNat (algebraMap ℝ R) 2, ← map_mul]
  norm_num

theorem Km_inverse (h : 8 ∣ m) (hp : 1 ≤ m) :
    ∃ y, Km m * y = 1 ∧ ∀ a : ℕ, a ≤ 8 → RC (2 * y^a) := by
  obtain ⟨u, v, hu, hv, e⟩ := Km_power h hp
  let x := Km m
  let y := u + half _ * x^7 * v
  have f : x * y = 1 := by
    apply twice_cancel
    calc
      _ = 2 * x * u + (2 * half _) * x^8 * v := by unfold y; ring
      _ = 2 * 1 := by rw [half_eq, one_mul, mul_one]; exact e.symm
  refine ⟨y, f, ?_⟩
  intro a ha
  induction a with
  | zero => rw [pow_zero, mul_one]; exact RC.lit 2
  | succ a ih =>
    have d : x^8 * y^(a + 1) = x^(7 - a) := by
      calc
        _ = x^((7 - a) + (a + 1)) * y^(a + 1) := by rw [show 7 - a + (a + 1) = 8 by omega]
        _ = _ := by rw [pow_add, mul_assoc, ← mul_pow, f, one_pow, mul_one]
    have b : 2 * y^(a + 1) = (2 * y^a) * u + x^(7 - a) * v := by
      calc
        _ = (2 * x * u + x^8 * v) * y^(a + 1) := by rw [← e]
        _ = (2 * y^a) * u * (x * y) + (x^8 * y^(a + 1)) * v := by rw [pow_succ y]; ring
        _ = _ := by rw [f, d, mul_one]
    rw [b]
    exact ((ih (by omega)).mul hu).add (((Km_reg _).pow _).mul hv)

end Fault.Arithmetic.Q2

namespace Fault.Arithmetic.Q2

def W {R : Type*} [CommRing R] (t : R) := 1 - t^2
def B {R : Type*} [CommRing R] (t : R) := 1 - 2 * t
def C {R : Type*} [CommRing R] (t : R) := (B t)^2 - t^2

abbrev M (m : ℕ) := Cen (path m (-1))

structure Frame (m : ℕ) where
  t : M m
  ht : RC t
  kt : Km m * t = 2
  depth : ∀ (a : ℕ), a < 8 → ∃ v, RC v ∧ t^(a + 1) = 2^a * v
  w : M m
  hw : RC w
  ww : W t * w = 1

namespace Frame
variable {m : ℕ}

theorem exists_frame (h : 8 ∣ m) (hp : 1 ≤ m) : Nonempty (Frame m) := by
  obtain ⟨y, hy, b⟩ := Km_inverse h hp
  have a : RC (2 * y) := by simpa only [pow_one] using b 1 (by decide)
  have d : ∀ l : ℕ, l < 8 → ∃ v, RC v ∧ (2 * y)^(l + 1) = 2^l * v := by
    intro l hl
    refine ⟨_, b (l + 1) hl, ?_⟩
    rw [mul_pow, pow_succ (2 : M m), mul_assoc]
  obtain ⟨v, hv, e⟩ := d 1 (by decide)
  obtain ⟨w, hw, ww⟩ := hv.neg.unit
  refine ⟨⟨2 * y, a, ?_, d, w, hw, ?_⟩⟩
  · rw [mul_left_comm, hy, mul_one]
  rw [W, e, pow_one, show 1 - 2 * v = 1 + 2*-v by ring, ww]

variable (f : Frame m)

def z : M m := half _ * Km m

theorem zt : z (m := m) * f.t = 1 := by
  rw [z, mul_assoc, f.kt, mul_comm, half_eq]

theorem xy : Km m = 2 * z (m := m) := by rw [z, ← mul_assoc, half_eq, one_mul]

theorem series_unit {u : M m} (h : RC u) : IU (1 + f.t * u) := by
  obtain ⟨v, hv, e⟩ := f.depth 1 (by decide)
  rw [pow_one] at e
  exact h.nil_unit f.ht hv e

theorem t9 : ∃ v, RC v ∧ f.t^9 = 128 * v := by
  obtain ⟨u, a, e⟩ := f.depth 7 (by decide)
  refine ⟨_, a.mul f.ht, ?_⟩
  rw [pow_succ f.t 8, e]
  ring

end Frame
end Fault.Arithmetic.Q2

/- Scaled derivatives at the negative-reflection path.
   jet(n,r) starts in degree r as a rational function of t. -/
namespace Fault.Arithmetic.Q2

variable {R : Type*} [CommRing R]

def jet (t w : R) (n : ℕ) : ℕ → R
| 0 => 1
| 1 => t * w
| r + 2 => t * w * ((2 * (r : R) + 3) * jet t w n (r + 1) + t * ((n : R)^2 - ((r : R) + 1)^2) * jet t w n r)

theorem jet0 (t w : R) (n : ℕ) : jet t w n 0 = 1 := rfl

theorem jet1 (t w : R) (n : ℕ) : jet t w n 1 = t * w := rfl

theorem jet_step (t w : R) (n r : ℕ) : jet t w n (r + 2) =
    t * w * ((2 * (r : R) + 3) * jet t w n (r + 1) + t * ((n : R)^2 - ((r : R) + 1)^2) * jet t w n r) := by
  rw [jet]

theorem ode_mul {x t w u a b : R} (kt : x * t = 2) (ww : W t * w = 1)
    (e : (x^2 - 4) * u = x * a + b) : -4 * u = -2 * t * w * a - t^2 * w * b := by
  calc
    _ = -4 * (W t * w) * u := by rw [ww, mul_one]
    _ = -(t^2 * w) * ((x^2 - 4) * u) := by
      calc
        _ = -w * ((x * t)^2 - 4 * t^2) * u := by rw [kt]; unfold W; ring
        _ = _ := by ring
    _ = -(x * t) * t * w * a - t^2 * w * b := by rw [e]; ring
    _ = _ := by rw [kt]

theorem jet_deriv {x t w : R} {n : ℕ} (kt : x * t = 2) (ww : W t * w = 1)
    (h : Q x n = 0) (r : ℕ) :
    (-4)^r * jval x n r = P x n * 2^r * jet t w n r := by
  induction r using twoStep with
  | z => simp [jet0]
  | s =>
    have a := ode_mul (u := jval x n 1) (a := -P x n) (b := 0) kt ww (by
      rw [jval_one, h]; ring)
    rw [pow_one, pow_one, jet1, a]; ring
  | h r a b =>
    have c := ode_mul (u := jval x n (r + 2)) (a := -(2 * (r : R) + 3) * jval x n (r + 1))
      (b := ((n : R)^2 - ((r : R) + 1)^2) * jval x n r) kt ww (by rw [jval_ode]; ring)
    calc
      _ = (-4)^(r + 1) * (-4 * jval x n (r + 2)) := by rw [pow_succ _ (r + 1), mul_assoc]
      _ = 2 * t * w * (2 * (r : R) + 3) * ((-4)^(r + 1) * jval x n (r + 1)) +
          4 * t^2 * w * ((n : R)^2 - ((r : R) + 1)^2) * ((-4)^r * jval x n r) := by
        rw [c, pow_succ _ r]; ring
      _ = _ := by rw [a, b, jet_step, pow_succ _ (r + 1), pow_succ _ r]; ring

variable [Algebra ℝ R]

def jetSum (t w : R) (n : ℕ) (f : ℕ → ℝ) : R :=
  ∑ r ∈ Finset.range n, algebraMap ℝ R (f r) * jet t w n r

theorem jet_P {x t w : R} {n : ℕ} (kt : x * t = 2) (ww : W t * w = 1) (h : Q x n = 0) :
    P (x - 4) n = P x n * jetSum t w n β := by
  rw [sub_eq_add_neg, shiftP, jetSum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro r _
  have a : algebraMap ℝ R (β r) = 2^r * facI R r := by
    rw [β, div_eq_mul_inv, map_mul, map_pow, map_ofNat, facI]
  rw [mul_assoc, mul_comm (jval _ _ _), jet_deriv kt ww h, a]
  ring

theorem jet_Q {x t w : R} {n : ℕ} (kt : x * t = 2) (ww : W t * w = 1) (h : Q x n = 0) :
    Q (x - 4) n = -4 * (n : R) * P x n * jetSum t w n γ := by
  rw [sub_eq_add_neg, shiftQ, h, zero_add, jetSum, Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro r _
  have a : algebraMap ℝ R (γ r) = 2^r * facI R (r + 1) := by
    rw [γ, div_eq_mul_inv, map_mul, map_pow, map_ofNat, facI]
  rw [mul_assoc (facI _ _), mul_comm (jval _ _ _), jet_deriv kt ww h, a]
  ring

end Fault.Arithmetic.Q2

/- Rational expressions regular in the inverse-path variable. The split
   lemma permits any finite number of formal divisions by t, even when
   that number grows with the size of the grid. -/
namespace Fault.Arithmetic.Q2

variable {m : ℕ} {f : Frame m} {x y : M m}

abbrev sc (a : ℝ) : M m := algebraMap ℝ (M m) a

inductive Series (f : Frame m) : M m → Prop
| con {a : ℝ} : Regular 2 a → Series f (sc a)
| var : Series f f.t
| add {x y} : Series f x → Series f y → Series f (x + y)
| mul {x y} : Series f x → Series f y → Series f (x * y)
| inv {x y} : Series f x → RC y → (1 + f.t * x) * y = 1 → Series f y

namespace Series

theorem reg (h : Series f x) : RC x := by
  induction h with
  | con a => exact RC.real a
  | var => exact f.ht
  | add _ _ a b => exact a.add b
  | mul _ _ a b => exact a.mul b
  | inv _ h _ _ => exact h

theorem zero (f : Frame m) : Series f 0 := by
  simpa only [sc, map_zero] using con (f := f) (Regular.zero 2)

theorem one (f : Frame m) : Series f 1 := by
  simpa only [sc, map_one] using con (f := f) (Regular.one 2)

theorem nat (f : Frame m) (n : ℕ) : Series f n := by
  simpa only [sc, map_natCast] using con (f := f) (Regular.nat 2 n)

theorem int (f : Frame m) (n : ℤ) : Series f (n : M m) := by
  simpa only [sc, map_intCast] using con (f := f) (Regular.int 2 n)

theorem lit (f : Frame m) (n : ℕ) [n.AtLeastTwo] : Series f (OfNat.ofNat n) := by
  simpa only [Nat.cast_ofNat] using nat f (OfNat.ofNat n)

theorem neg (h : Series f x) : Series f (-x) := by
  simpa only [sc, map_neg, map_one, neg_one_mul] using
    (con (Regular.one 2).neg).mul h

theorem sub (h : Series f x) (k : Series f y) : Series f (x - y) := by
  rw [sub_eq_add_neg]
  exact h.add k.neg

theorem pow (h : Series f x) (n : ℕ) : Series f (x^n) := by
  induction n with
  | zero => rw [pow_zero]; exact one f
  | succ n a => rw [pow_succ]; exact a.mul h

theorem sum {ι : Type*} (s : Finset ι) {g : ι → M m}
    (h : ∀ i ∈ s, Series f (g i)) : Series f (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact zero _
  | @insert i s e ih =>
    rw [Finset.sum_insert e]
    exact (h i (by simp)).add (ih (fun j hj => h j (by simp [hj])))

theorem split (h : Series f x) :
    ∃ a : ℝ, ∃ u, Regular 2 a ∧ Series f u ∧ x = sc a + f.t * u := by
  induction h with
  | @con a h => exact ⟨a, 0, h, zero f, by simp⟩
  | var => exact ⟨0, 1, Regular.zero 2, one f, by simp [sc]⟩
  | add _ _ h k =>
    obtain ⟨a, u, ha, hu, e⟩ := h
    obtain ⟨b, v, hb, hv, d⟩ := k
    refine ⟨_, _, ha.add hb, hu.add hv, ?_⟩
    rw [e, d]; unfold sc; rw [map_add]; ring
  | @mul x y hx hy h k =>
    obtain ⟨a, u, ha, hu, e⟩ := h
    obtain ⟨b, v, hb, hv, d⟩ := k
    refine ⟨_, _, ha.mul hb, (hu.mul hy).add ((con ha).mul hv), ?_⟩
    rw [e, d]; unfold sc; rw [map_mul]; ring
  | @inv x y h b e _ =>
    refine ⟨_, _, Regular.one 2, (h.mul (inv h b e)).neg, ?_⟩
    unfold sc; rw [map_one]
    calc
      _ = (1 + f.t * x) * y + f.t*-(x * y) := by ring
      _ = _ := by rw [e]

theorem unit (h : Series f x) :
    ∃ y, Series f y ∧ (1 + f.t * x) * y = 1 := by
  obtain ⟨y, a, b⟩ := f.series_unit h.reg
  exact ⟨y, inv h a b, b⟩

theorem sw (f : Frame m) : Series f f.w := by
  apply inv (var (f := f)).neg f.hw
  rw [show 1 + f.t * (-f.t) = W f.t by unfold W; ring, f.ww]

theorem sW (f : Frame m) : Series f (W f.t) := (one f).sub (var.pow 2)

theorem sB (f : Frame m) : Series f (B f.t) := (one f).sub ((lit f 2).mul var)

theorem sC (f : Frame m) : Series f (C f.t) := ((sB f).pow 2).sub (var.pow 2)

end Series
end Fault.Arithmetic.Q2

namespace Fault.Arithmetic.Q2
variable {m : ℕ} {f : Frame m} {x y : M m}

namespace Frame
variable (f : Frame m)

def d : M m := jetSum f.t f.w m β
def e : M m := jetSum f.t f.w m γ

theorem jet_order (r n : ℕ) :
    ∃ u, Series f u ∧ jet f.t f.w n r = f.t^r * u := by
  induction r using twoStep with
  | z => exact ⟨1, Series.one f, by simp [jet0]⟩
  | s => exact ⟨_, Series.sw f, by simp [jet1]⟩
  | h r a b =>
    obtain ⟨u, hu, e⟩ := a
    obtain ⟨v, hv, h⟩ := b
    have p := ((Series.lit f 2).mul (Series.nat f r)).add (.lit _ 3)
    have q := ((Series.nat f n).pow 2).sub (((Series.nat f r).add (.one _)).pow 2)
    refine ⟨_, (Series.sw f).mul ((p.mul hv).add (q.mul hu)), ?_⟩
    rw [jet_step, e, h, pow_succ _ (r + 1), pow_succ _ r]
    ring

theorem tail (g : ℕ → ℝ) (h : ∀ r, Regular 2 (g r)) (l : ℕ) (b : l ≤ m) :
    ∃ u, Series f u ∧ jetSum f.t f.w m g =
      (∑ r ∈ Finset.range l, sc (g r) * jet f.t f.w m r) + f.t^l * u := by
  have s : ∀ r ∈ Finset.Ico l m, ∃ u, Series f u ∧
      sc (g r) * jet f.t f.w m r = f.t^l * u := by
    intro r hr
    obtain ⟨v, a, e⟩ := f.jet_order r m
    refine ⟨_, (Series.con (h r)).mul ((Series.var.pow (r - l)).mul a), ?_⟩
    have c : f.t^r = f.t^l * f.t^(r - l) := by
      rw [← pow_add, Nat.add_sub_of_le (Finset.mem_Ico.mp hr).1]
    rw [e, c]; ring
  choose! u a e using s
  refine ⟨_, Series.sum _ a, ?_⟩
  rw [jetSum, ← Finset.sum_range_add_sum_Ico _ b, Finset.mul_sum]
  exact congrArg (_ + ·) (Finset.sum_congr rfl e)

theorem d_start (b : 1 ≤ m) : ∃ u, Series f u ∧ f.d = 1 + f.t * u := by
  obtain ⟨u, a, e⟩ := f.tail β β_reg 1 b
  exact ⟨u, a, by simpa [d, β, jet0, sc] using e⟩

theorem e_start (b : 1 ≤ m) : ∃ u, Series f u ∧ f.e = 1 + f.t * u := by
  obtain ⟨u, a, e⟩ := f.tail γ γ_reg 1 b
  exact ⟨u, a, by simpa [Frame.e, γ, jet0, sc] using e⟩

theorem P_shift (b : 1 ≤ m) : P (Km m - 4) m = P (Km m) m * f.d :=
  jet_P f.kt f.ww (Km_zero b)

theorem Q_shift (b : 1 ≤ m) : Q (Km m - 4) m = -4 * (m : M m) * P (Km m) m * f.e :=
  jet_Q f.kt f.ww (Km_zero b)

end Frame

structure Tr (f : Frame m) where
  di : M m
  sd : Series f di
  dd : f.d * di = 1
  ei : M m
  se : Series f ei
  ee : f.e * ei = 1
  ci : M m
  sC : Series f ci
  cc : C f.t * ci = 1

theorem Frame.transfer (f : Frame m) (b : 1 ≤ m) : Nonempty (Tr f) := by
  obtain ⟨d, hd, ed⟩ := f.d_start b
  obtain ⟨e, he, ee⟩ := f.e_start b
  obtain ⟨v, sv, hv⟩ := hd.unit
  obtain ⟨u, su, hu⟩ := he.unit
  obtain ⟨w, sw, hw⟩ := ((Series.lit f 4).neg.add ((Series.lit f 3).mul .var)).unit
  refine ⟨⟨v, sv, by rw [ed, hv], u, su, by rw [ee, hu], w, sw, ?_⟩⟩
  rw [show C f.t = 1 + f.t * (-4 + 3 * f.t) by unfold C B; ring, hw]

namespace Tr
variable (q : Tr f)
def L : M m := -C f.t * f.d * q.ei
def V : M m := f.e * q.di
def H : M m := q.ci * q.di

theorem sL (b : 1 ≤ m) : Series f q.L := by
  obtain ⟨u, a, e⟩ := f.d_start b
  rw [L, e]
  exact ((Series.sC f).neg.mul ((Series.one f).add (.mul .var a))).mul q.se

theorem sV (b : 1 ≤ m) : Series f q.V := by
  obtain ⟨u, a, e⟩ := f.e_start b
  rw [V, e]
  exact ((Series.one f).add (.mul .var a)).mul q.sd

theorem sH : Series f q.H := q.sC.mul q.sd

end Tr
end Fault.Arithmetic.Q2

/- Simultaneous errors modulo 64 and t^n, with regular series witnesses.
   The series witnesses are needed later because of the pole shifts. -/
namespace Fault.Arithmetic.Q2

variable {m n : ℕ} {f : Frame m} {x y z : M m}

def Err (f : Frame m) (n : ℕ) (x : M m) :=
  ∃ u v, Series f u ∧ Series f v ∧ x = 64 * u + f.t^n * v

namespace Err

theorem zero (f : Frame m) (n : ℕ) : Err f n 0 :=
  ⟨0, 0, .zero _, .zero _, by simp⟩

theorem reg (h : Err f n x) : Series f x := by
  obtain ⟨u, v, a, b, e⟩ := h
  rw [e]
  exact ((Series.lit f 64).mul a).add ((Series.var.pow n).mul b)

theorem of_zero (a : Series f x) : Err f 0 x :=
  ⟨0, x, .zero _, a, by simp⟩

theorem of_mod (a : Series f x) : Err f n (64 * x) :=
  ⟨x, 0, a, .zero _, by simp⟩

theorem of_var (a : Series f x) : Err f n (f.t^n * x) :=
  ⟨0, x, .zero _, a, by simp⟩

theorem step (h : Err f n x) : Err f (n + 1) (f.t * x) := by
  obtain ⟨u, v, a, b, e⟩ := h
  exact ⟨_, _, Series.var.mul a, b, by rw [e, pow_succ]; ring⟩

theorem mul (h : Err f n x) (k : Series f y) : Err f n (x * y) := by
  obtain ⟨u, v, a, b, e⟩ := h
  exact ⟨_, _, a.mul k, b.mul k, by rw [e]; ring⟩

theorem add (h : Err f n x) (k : Err f n y) : Err f n (x + y) := by
  obtain ⟨u, v, a, b, e⟩ := h
  obtain ⟨c, d, g, j, p⟩ := k
  exact ⟨_, _, a.add g, b.add j, by rw [e, p]; ring⟩

theorem neg (h : Err f n x) : Err f n (-x) := by
  obtain ⟨u, v, a, b, e⟩ := h
  exact ⟨_, _, a.neg, b.neg, by rw [e]; ring⟩

theorem trans (h : Err f n (x - y)) (k : Err f n (y - z)) : Err f n (x - z) := by
  rw [show x - z = x - y + (y - z) by ring]
  exact h.add k

theorem modint (f : Frame m) (n : ℕ) (z : ℤ) :
    Err f n ((z : M m) - ((z % 64 : ℤ) : M m)) := by
  have a : z - z % 64 = 64 * (z / 64) := by omega
  have e := congrArg (fun w : ℤ => (w : M m)) a
  simp only [Int.cast_sub, Int.cast_mul, Int.cast_ofNat] at e
  rw [e]
  exact of_mod (Series.int _ _)

theorem modreal {a : ℝ} {b : ℤ} (h : Modulo 2 6 a b) :
    Err f n (sc a - (b : M m)) := by
  obtain ⟨u, hu, e⟩ := h
  have q : a - (b : ℝ) = 64 * u := by norm_num at e; linarith
  have g := congrArg (algebraMap ℝ (M m)) q
  simp only [map_sub, map_intCast, map_mul, map_ofNat] at g
  unfold sc; rw [g]
  exact of_mod (Series.con hu)

end Err

def peval {R : Type*} [CommRing R] (t : R) : List ℤ → R
| [] => 0
| a::l => (a : R) + t * peval t l

theorem peval_series (f : Frame m) (l : List ℤ) : Series f (peval f.t l) := by
  induction l with
  | nil => exact Series.zero _
  | cons a l ih => exact (Series.int _ _).add (Series.var.mul ih)

def Ap (f : Frame m) (n : ℕ) (x : M m) (l : List ℤ) :=
  Err f n (x - peval f.t l)

namespace Ap
variable {l k : List ℤ}

theorem reg (h : Ap f n x l) : Series f x := by
  simpa only [sub_add_cancel] using (Err.reg h).add (peval_series f l)

theorem id (f : Frame m) (n : ℕ) (l : List ℤ) : Ap f n (peval f.t l) l := by
  unfold Ap; rw [sub_self]; exact Err.zero _ _

theorem cong (h : Ap f n x l) (e : l = k) : Ap f n x k := by rw [← e]; exact h

theorem adjust (h : Ap f n x l) (e : Err f n (y - x)) : Ap f n y l := e.trans h

theorem empty (h : Series f x) : Ap f 0 x [] := by
  unfold Ap; rw [peval, sub_zero]; exact Err.of_zero h

theorem nil (h : Err f n x) : Ap f n x [] := by
  unfold Ap; rw [peval, sub_zero]; exact h

theorem zero (f : Frame m) (n : ℕ) : Ap f n 0 [] := nil (Err.zero _ _)

theorem int (f : Frame m) (n : ℕ) (a : ℤ) : Ap f n (a : M m) [a] := by
  unfold Ap; simp [peval]; exact Err.zero _ _

theorem one (f : Frame m) (n : ℕ) : Ap f n 1 [1] := by simpa using int f n 1

theorem var (f : Frame m) (n : ℕ) : Ap f n f.t [0, 1] := by
  unfold Ap; simp [peval]; exact Err.zero _ _

theorem real {a : ℝ} {b : ℤ} (h : Modulo 2 6 a b) : Ap f n (sc a) [b] := by
  unfold Ap; simp only [peval, mul_zero, add_zero]; exact Err.modreal h

theorem cons_raw {a : ℤ} (h : Ap f n x l) :
    Ap f (n + 1) ((a : M m) + f.t * x) (a::l) := by
  unfold Ap; rw [peval, add_sub_add_left_eq_sub, ← mul_sub]
  exact Err.step h

theorem cons (a : ℤ) (h : Ap f n x l) :
    Ap f (n + 1) ((a : M m) + f.t * x) (a % 64::l) := by
  apply (cons_raw h).adjust (x := ((a % 64 : ℤ) : M m) + f.t * x)
  rw [add_sub_add_right_eq_sub]
  exact Err.modint _ _ _

end Ap
end Fault.Arithmetic.Q2
