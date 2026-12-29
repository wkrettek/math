import GridFault.Arithmetic.Lifting
import GridFault.Families.FirstPrimes
import Mathlib.NumberTheory.LegendreSymbol.Basic

/-!
# Relative orders of new roots and a divisor test
-/

noncomputable section

/- Independent prime factors can be combined without a bound on their number or exponents. -/
namespace Fault.Lattice.Prime19457
open Arithmetic

variable {p N a b q u : ℕ}

/-- One common odd exponent inverts all multiplier frequencies. -/
def Compatible (N p u : ℕ) :=
  Odd u ∧ u.Coprime (2 * N) ∧ u.Coprime (p^4 - 1) ∧
    ∃ d : ℕ, Odd d ∧ u ∣ p^d + 1

theorem Compatible.one (N p : ℕ) : Compatible N p 1 :=
  ⟨by decide, by simp, by simp, 1, by decide, one_dvd _⟩

theorem extend {r d e : ℕ} (h : r ∣ p^d + 1) (k : Odd e) : r ∣ p^(d * e) + 1 := by
  rw [pow_mul]
  apply h.trans
  have g := k.add_dvd_pow_add_pow ((p : ℤ)^d) 1
  rw [one_pow] at g
  exact_mod_cast g

theorem Compatible.mul (x : Compatible N p a) (y : Compatible N p b) :
    Compatible N p (a * b) := by
  obtain ⟨ha, ua, va, d, hd, h⟩ := x
  obtain ⟨hb, ub, vb, e, he, g⟩ := y
  have t : a.lcm b ∣ p^(d * e) + 1 := Nat.lcm_dvd (extend h he)
    (by rw [mul_comm d e]; exact extend g hd)
  have r : Odd (a.lcm b) := (ha.mul hb).of_dvd_nat
    (Nat.lcm_dvd (dvd_mul_right ..) (dvd_mul_left ..))
  have l : a * b ∣ (a.lcm b)^2 := by
    rw [sq]; exact mul_dvd_mul (Nat.dvd_lcm_left ..) (Nat.dvd_lcm_right ..)
  exact ⟨ha.mul hb, Nat.coprime_mul_iff_left.mpr ⟨ua, ub⟩,
    Nat.coprime_mul_iff_left.mpr ⟨va, vb⟩, _, (hd.mul he).mul r.pow,
    lift_reflection r t l⟩

theorem Compatible.power (x : Compatible N p a) (k : ℕ) : Compatible N p (a^k) := by
  induction k with
  | zero => rw [pow_zero]; exact one ..
  | succ k ih => rw [pow_succ]; exact ih.mul x

theorem Compatible.orders (x : Compatible N p u) (h : p.Prime) (l : 4 < p)
    (d : 4 ∣ N) (s : 2 * N ∣ p - 1) : Orders N p u := by
  obtain ⟨_, a, b, k, _, e⟩ := x
  exact ⟨h, l, d, s, a, b, k, e⟩

end Fault.Lattice.Prime19457

/- An elementary geometric sum constructs a fresh compatible prime beyond any prescribed bound. -/
namespace Fault.Lattice.Prime19457
open Arithmetic Finset

variable {p k q N : ℕ}

def quotient (p k : ℕ) := ∑ i ∈ range k, (-(p : ℤ))^i

theorem factorization (p : ℕ) (hk : Odd k) :
    (p + 1 : ℤ) * quotient p k = (p : ℤ)^k + 1 := by
  have e := mul_geom_sum (-(p : ℤ)) k
  rw [hk.neg_pow] at e
  unfold quotient
  linear_combination -e

theorem large_factor (p : ℕ) (kq : k.Prime) (hk : Odd k) (hp : 1 < p) :
    ∃ q, q.Prime ∧ k ≤ q ∧ q ∣ p^k + 1 := by
  have F := factorization p hk
  have A : (quotient p k).natAbs ≠ 1 := by
    intro e
    have b := Nat.pow_lt_pow_right hp kq.one_lt
    rw [pow_one] at b
    have v : (p : ℤ) < (p : ℤ)^k := by exact_mod_cast b
    have z : quotient p k = 1 ∨ quotient p k = -1 := by omega
    rcases z with z|z <;> rw [z] at F <;> linarith
  obtain ⟨q, hq, g⟩ := Nat.exists_prime_and_dvd A
  have r : (q : ℤ) ∣ quotient p k := Int.natAbs_dvd_natAbs.mp (by simpa using g)
  have h : q ∣ p^k + 1 := by
    have s : (q : ℤ) ∣ (p : ℤ)^k + 1 := by rw [← F]; exact dvd_mul_of_dvd_right r _
    exact_mod_cast s
  refine ⟨q, hq, ?_, h⟩
  by_contra! l
  letI : Fact q.Prime := ⟨hq⟩
  have n : (-(p : ZMod q))^k = 1 := by
    have w := (CharP.cast_eq_zero_iff (ZMod q) q _).mpr h
    rw [Nat.cast_add, Nat.cast_pow, Nat.cast_one] at w
    rw [hk.neg_pow, eq_neg_of_add_eq_zero_left w, neg_neg]
  have x : -(p : ZMod q) ≠ 0 := by
    intro e
    rw [e, zero_pow kq.ne_zero] at n
    exact zero_ne_one n
  have e := pow_gcd_eq_one _ n (ZMod.pow_card_sub_one_eq_one x)
  have c := kq.coprime_iff_not_dvd.mpr
    (Nat.not_dvd_of_pos_of_lt (show 0 < q - 1 by have := hq.one_lt; omega) (by omega : q - 1 < k))
  rw [c.gcd_eq_one, pow_one] at e
  have y := (CharP.intCast_eq_zero_iff (ZMod q) q _).mpr r
  simp only [quotient, Int.cast_sum, Int.cast_pow, Int.cast_neg, Int.cast_natCast, e,
    one_pow, sum_const, card_range, nsmul_eq_mul, mul_one] at y
  have d := (CharP.cast_eq_zero_iff (ZMod q) q k).mp y
  exact (Nat.ne_of_lt l) ((Nat.dvd_prime kq).mp d |>.resolve_left hq.ne_one)

end Fault.Lattice.Prime19457

/- For the ninth roots, Frobenius is reflection, and the paired equations have rational trace coefficients. -/
namespace Fault.Lattice.Nine
open Arithmetic

variable {K : Type} [Field K] {x y a b X Y : K}

theorem cubic (h : x^9 = 1) (n : x ≠ 1) :
    (omegaPair x + 1) * (omegaPair x^3 - 3 * omegaPair x + 1) = 0 := by
  have u := power_unit (by decide) h
  apply mul_right_cancel₀ (mul_ne_zero (pow_ne_zero 4 u) (sub_ne_zero.mpr n))
  rw [zero_mul]
  unfold omegaPair
  field_simp
  linear_combination x^5 * h

theorem product (na : a ≠ 0) (nx : X ≠ 0) :
    (omegaPair (a * X) - omegaPair (a * X⁻¹))^2 = (omegaPair a^2 - 4) * (omegaPair X^2 - 4) := by
  unfold omegaPair
  field_simp
  ring

theorem twin (ha : a^256 = 1) (hb : b^256 = 1) (hx : X^9 = 1) (hy : Y^9 = 1)
    (e : omegaPair (a * X) + omegaPair (b * Y) = 4)
    (f : omegaPair (a * X⁻¹) + omegaPair (b * Y⁻¹) = 4) :
    omegaPair a * omegaPair X + omegaPair b * omegaPair Y = 8 ∧
    (omegaPair a^2 - 4) * (omegaPair X^2 - 4) = (omegaPair b^2 - 4) * (omegaPair Y^2 - 4) := by
  constructor
  · unfold omegaPair at *
    simp only [mul_inv, inv_inv] at e f
    linear_combination e + f
  · rw [← product (power_unit (by decide) ha) (power_unit (by decide) hx),
        ← product (power_unit (by decide) hb) (power_unit (by decide) hy)]
    rw [show omegaPair (a * X) - omegaPair (a * X⁻¹) = -(omegaPair (b * Y) - omegaPair (b * Y⁻¹))
      by linear_combination e - f, neg_sq]

variable [CharP K 19457]

theorem conjugate (ha : a^256 = 1) (hb : b^256 = 1) (hx : X^9 = 1) (hy : Y^9 = 1)
    (e : omegaPair (a * X) + omegaPair (b * Y) = 4) :
    omegaPair (a * X⁻¹) + omegaPair (b * Y⁻¹) = 4 := by
  letI : Fact (Nat.Prime 19457) := ⟨Prime19457.prime⟩
  let F := frobenius K 19457
  have base (z : K) (h : z^256 = 1) : F z = z := by
    change z^19457 = z
    rw [show 19457 = (256 : ℕ) * 76 + 1 by decide, pow_succ, pow_mul, h, one_pow, one_mul]
  have twist (z : K) (h : z^9 = 1) : F z = z⁻¹ := by
    apply mul_right_cancel₀ (power_unit (by decide) h)
    rw [inv_mul_cancel₀ (power_unit (by decide) h)]
    change z^19457 * z = 1
    rw [← pow_succ]
    exact one_if_multiple h (by decide)
  have q := congrArg F e
  simpa only [omegaPair, map_add, map_mul, map_inv₀, map_ofNat, base _ ha, base _ hb,
    twist _ hx, twist _ hy] using q

end Fault.Lattice.Nine

/- A common rational parameter for both coordinates of a nonconstant resonance. -/
namespace Fault.Lattice.Cross
open Polynomial Finset

variable {K : Type} [Field K] {x y z s t : K}

/-- A rational parameter for the nonconstant part of the trace curve. -/
def left (z : K) := z * (1 - z) / (1 + z)
def right (z : K) := -(1 - z) / (z * (1 + z))

theorem param (h2 : (2 : K) ≠ 0) (hx : x ≠ 0) (hy : y ≠ 0) (h : x ≠ 1 ∨ y ≠ 1)
    (e : omegaPair x + omegaPair y = 4) :
    ∃ z : K, z ≠ 0 ∧ 1 - z ≠ 0 ∧ 1 + z ≠ 0 ∧ x = left z ∧ y = right z := by
  have q : (x - 1)^2 * y + (y - 1)^2 * x = 0 := by
    unfold omegaPair at e
    field_simp at e
    linear_combination e
  have ny : y - 1 ≠ 0 := by
    intro w
    have r := sub_eq_zero.mp w
    subst y
    simp at q
    exact (h.resolve_right (not_not.mpr rfl)) (sub_eq_zero.mp q)
  have nx : x - 1 ≠ 0 := by
    intro w
    have r := sub_eq_zero.mp w
    subst x
    simp at q
    exact ny q
  let z := (x - 1) / (y - 1)
  have nz : z ≠ 0 := div_ne_zero nx ny
  have a : z * (y - 1) = x - 1 := div_mul_cancel₀ _ ny
  have b : z^2 * y + x = 0 := by
    apply mul_right_cancel₀ (pow_ne_zero 2 ny)
    rw [zero_mul]
    linear_combination q + (z * (y - 1) + (x - 1)) * y * a
  have c : z * (1 + z) * y = z - 1 := by linear_combination a + b
  have w : 1 + z ≠ 0 := by
    intro v
    rw [v, mul_zero, zero_mul] at c
    exact h2 (by linear_combination v + c)
  have t : 1 - z ≠ 0 := by
    intro v
    exact mul_ne_zero (mul_ne_zero nz w) hy (by rw [c]; linear_combination -v)
  refine ⟨z, nz, t, w, ?_, ?_⟩
  · rw [left, eq_div_iff w]
    linear_combination (1 + z) * b - z * c
  · rw [right, eq_div_iff (mul_ne_zero nz w)]
    linear_combination c

end Fault.Lattice.Cross

/- A multiplicative translate of the trace curve has at most four common nonconstant points unless the
translate is trivial. -/
namespace Fault.Lattice.Cross
open Polynomial Finset

variable {K : Type} [Field K] {z s t : K}

def quart (s t : K) : K[X] :=
  C (s - t⁻¹) * X^4 + C (4 - 2 * s - 2 * t⁻¹) * X^3 + C (s + s⁻¹ - t - t⁻¹) * X^2 +
    C (2 * s⁻¹ + 2 * t - 4) * X^1 + C (s⁻¹ - t) * X^0

theorem degree4 (s t : K) : (quart s t).natDegree ≤ 4 := by
  have h (c : K) (n : ℕ) (e : n ≤ 4) : (C c * X^n).natDegree ≤ 4 :=
    (natDegree_C_mul_le ..).trans (by rw [natDegree_X_pow]; exact e)
  unfold quart
  repeat' first | apply (natDegree_add_le ..).trans; apply max_le | exact h _ _ (by decide)

theorem nonzero (h4 : (4 : K) ≠ 0) (e : s ≠ 1 ∨ t ≠ 1) : quart s t ≠ 0 := by
  intro d
  have a := congrArg (fun g : K[X] => g.coeff 4) d
  have b := congrArg (fun g : K[X] => g.coeff 3) d
  simp only [quart, coeff_add, coeff_C_mul_X_pow, coeff_zero] at a b
  norm_num at a b
  have q : s = 1 := by
    apply mul_left_cancel₀ h4
    linear_combination 2 * a - b
  subst s
  have u : t = 1 := by
    have l : t⁻¹ = 1 := by linear_combination -a
    simpa using congrArg Inv.inv l
  exact e.elim (fun h => h rfl) (fun h => h u)

theorem on_curve (nz : z ≠ 0) (na : 1 - z ≠ 0) (nb : 1 + z ≠ 0)
    (e : omegaPair (s * left z) + omegaPair (t * right z) = 4) :
    (quart s t).eval z = 0 := by
  have v : (omegaPair (s * left z) + omegaPair (t * right z) - 4) * (z * (1 - z) * (1 + z)) =
      (quart s t).eval z := by
    simp only [quart, eval_add, eval_mul, eval_C, eval_pow, eval_X,
      omegaPair, left, right, mul_inv, inv_div, div_neg]
    generalize s⁻¹ = a
    generalize t⁻¹ = b
    field_simp
    ring
  rw [← v, e, sub_self, zero_mul]

end Fault.Lattice.Cross

/- A Frobenius orbit on a nontrivial intersection closes in at most four steps. -/
namespace Fault.Lattice.Cross
open Polynomial Finset

variable {K : Type} [Field K] {z s t x y : K} {p a b L : ℕ} [CharP K p] [Fact p.Prime]

theorem iterate_fix (u : K) (e : u^(p^b) = u) (k : ℕ) :
    iterateFrobenius K p (b * k) u = u := by
  change u^(p^(b * k)) = u
  rw [pow_mul]
  induction k with
  | zero => simp
  | succ k h => rw [pow_succ, pow_mul, h, e]

theorem cycle_gap {i j : ℕ} (h : i ≤ j)
    (q : iterateFrobenius K p (b * i) z = iterateFrobenius K p (b * j) z) :
    iterateFrobenius K p (b * (j - i)) z = z := by
  apply (iterateFrobenius K p (b * i)).injective
  rw [q]
  change (z^(p^(b * (j - i))))^(p^(b * i)) = z^(p^(b * j))
  rw [← pow_mul, ← pow_add, ← Nat.mul_add, Nat.sub_add_cancel h]

theorem short_cycle (h4 : (4 : K) ≠ 0) (hs : s^(p^b) = s) (ht : t^(p^b) = t)
    (hn : s ≠ 1 ∨ t ≠ 1) (nz : z ≠ 0) (na : 1 - z ≠ 0) (nb : 1 + z ≠ 0)
    (e : omegaPair (s * left z) + omegaPair (t * right z) = 4) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 ∧ iterateFrobenius K p (b * k) z = z := by
  let w (i : ℕ) := iterateFrobenius K p (b * i) z
  have root (i : ℕ) (_ : i ∈ range 5) : (quart s t).eval (w i) = 0 := by
    let f := iterateFrobenius K p (b * i)
    have r := congrArg f (on_curve nz na nb e)
    have q : f s = s := iterate_fix s hs i
    have v : f t = t := iterate_fix t ht i
    simp only [quart, eval_add, eval_mul, eval_C, eval_pow, eval_X] at r ⊢
    simp only [_root_.map_zero, _root_.map_add, _root_.map_mul, _root_.map_sub, _root_.map_pow,
      map_inv₀, map_ofNat, q, v] at r
    exact r
  classical
  by_contra h
  have inj : Set.InjOn w ↑(range 5) := by
    intro i hi j hj r
    simp only [mem_coe, mem_range] at hi hj
    rcases lt_trichotomy i j with l|l|l
    · exact (h ⟨j - i, by omega, by omega, cycle_gap l.le r⟩).elim
    · exact l
    · exact (h ⟨i - j, by omega, by omega, cycle_gap l.le r.symm⟩).elim
  have c := count_zeros _ (nonzero h4 hn) root inj
  rw [card_range] at c
  exact (by decide : ¬5 ≤ 4) (c.trans (degree4 _ _))

omit [CharP K p] in
theorem pin (h : x^(p^b - 1) = 1) : x^(p^b) = x := by
  have q : 1 ≤ p^b := Nat.one_le_pow _ _ (Fact.out : p.Prime).pos
  calc
    _ = x^(p^b - 1 + 1) := by rw [Nat.sub_add_cancel q]
    _ = x := by rw [pow_succ, h, one_mul]

theorem period_dvd (hx : x ≠ 0) (h : iterateFrobenius K p b x = x) :
    x^(p^b - 1) = 1 := by
  have q : 1 ≤ p^b := Nat.one_le_pow _ _ (Fact.out : p.Prime).pos
  apply mul_right_cancel₀ hx
  rw [← pow_succ, Nat.sub_add_cancel q, one_mul]
  exact h

end Fault.Lattice.Cross

/- Untwisting one factor in the joint conductor by a multiplicative translate of the trace curve. -/
namespace Fault.Lattice.Cross
open Finset

variable {K : Type} [Field K] {x y : K} {p a b L : ℕ} [CharP K p] [Fact p.Prime]

/-- A trace pair whose joint order divides the product comes from one of
five much smaller fields. No condition on the prime factorization of L. -/
theorem split (hp : 4 < p) (hL : 0 < L) (d : L ∣ (p^a - 1) * (p^b - 1))
    (hx : x^L = 1) (hy : y^L = 1) (e : omegaPair x + omegaPair y = 4) :
    (x^(p^a - 1) = 1 ∧ y^(p^a - 1) = 1) ∨
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 ∧ x^(p^(b * k) - 1) = 1 ∧ y^(p^(b * k) - 1) = 1 := by
  classical
  by_cases trivial : x^(p^a - 1) = 1 ∧ y^(p^a - 1) = 1
  · exact .inl trivial
  have h2 : (2 : K) ≠ 0 := by exact_mod_cast (show ((2 : ℕ) : K) ≠ 0 from
    mt (CharP.cast_eq_zero_iff K p 2).mp (Nat.not_dvd_of_pos_of_lt (by decide) (by omega)))
  have h4 : (4 : K) ≠ 0 := by rw [show (4 : K) = 2 * 2 by ring]; exact mul_ne_zero h2 h2
  have nx := power_unit hL hx
  have ny := power_unit hL hy
  have v : x ≠ 1 ∨ y ≠ 1 := by
    by_contra! r
    exact trivial (by simp only [r.1, r.2, one_pow, and_self])
  obtain ⟨z, nz, na, nb, rx, ry⟩ := param h2 nx ny v e
  have c := congrArg (iterateFrobenius K p a) e
  simp only [omegaPair, map_add, map_inv₀, map_ofNat] at c
  change omegaPair (x^(p^a)) + omegaPair (y^(p^a)) = 4 at c
  have r : 1 ≤ p^a := Nat.one_le_pow _ _ (Fact.out : p.Prime).pos
  have t : omegaPair (x^(p^a - 1) * left z) + omegaPair (y^(p^a - 1) * right z) = 4 := by
    rw [← rx, ← ry, ← pow_succ, ← pow_succ, Nat.sub_add_cancel r]
    exact c
  have hs : (x^(p^a - 1))^(p^b) = x^(p^a - 1) := by
    apply pin; rw [← pow_mul]; exact one_if_multiple hx d
  have ht : (y^(p^a - 1))^(p^b) = y^(p^a - 1) := by
    apply pin; rw [← pow_mul]; exact one_if_multiple hy d
  obtain ⟨k, u, w, l⟩ := short_cycle h4 hs ht (not_and_or.mp trivial) nz na nb t
  refine .inr ⟨k, u, w, period_dvd nx ?_, period_dvd ny ?_⟩
  · simp only [rx, left, map_div₀, map_mul, map_add, map_one, map_sub, l]
  · simp only [ry, right, map_div₀, map_mul, map_add, map_one, map_sub, map_neg, l]

end Fault.Lattice.Cross

/- A short relation for any two roots of unity, with no primality restriction on their common exponent. -/
namespace Fault.Lattice.Cross
open Polynomial Finset

variable {K : Type} [Field K] {l B i j k r : ℕ} {z a b : K}

theorem box (hl : 0 < l) (h : l < (B + 1) * (B + 1)) (ha : a^l = 1) (hb : b^l = 1) :
    ∃ i j k r, i ≤ B ∧ j ≤ B ∧ k ≤ B ∧ r ≤ B ∧
      ((i, j) : ℕ × ℕ) ≠ (k, r) ∧ a^i * b^j = a^k * b^r := by
  let f : ℕ × ℕ → K := fun (i, j) => a^i * b^j
  let s := range (B + 1) ×ˢ range (B + 1)
  have nd : (X^l - C (1 : K)) ≠ 0 := by
    intro e
    have t := natDegree_X_pow_sub_C (n := l) (r := (1 : K))
    rw [e, natDegree_zero] at t
    exact hl.ne' t.symm
  have w (x) (_ : x ∈ s) : (X^l - C (1 : K)).eval (f x) = 0 := by
    simp only [f, eval_sub, eval_pow, eval_X, eval_C, mul_pow]
    rw [← pow_mul, ← pow_mul, mul_comm x.1 l, mul_comm x.2 l, pow_mul, pow_mul, ha, hb,
        one_pow, one_pow, mul_one, sub_self]
  have fail : ¬ Set.InjOn f ↑s := by
    intro v
    have bnd := count_zeros _ nd w v
    rw [natDegree_X_pow_sub_C, show s.card = (B + 1) * (B + 1) by simp [s]] at bnd
    exact (not_le.mpr h) bnd
  unfold Set.InjOn at fail
  push_neg at fail
  obtain ⟨⟨i, j⟩, u, ⟨k, r⟩, v, e, q⟩ := fail
  simp only [s, mem_coe, mem_product, mem_range, Nat.lt_succ_iff] at u v
  exact ⟨i, j, k, r, u.1, u.2, v.1, v.2, q, e⟩

def term (K : Type) [Field K] (i j k : ℕ) : K[X] :=
  X^i * (1 - X)^j * (1 + X)^k

theorem term_degree (K : Type) [Field K] (i j k : ℕ) :
    (term K i j k).natDegree ≤ i + j + k := by
  have u : ((1 : K[X]) - X).natDegree ≤ 1 := (natDegree_sub_le ..).trans (by simp)
  have v : ((1 : K[X]) + X).natDegree ≤ 1 := (natDegree_add_le ..).trans (by simp)
  have t (g : K[X]) (h : g.natDegree ≤ 1) (n : ℕ) : (g^n).natDegree ≤ n := by
    rw [natDegree_pow]
    simpa using Nat.mul_le_mul_left n h
  exact (natDegree_mul_le ..).trans (Nat.add_le_add
    ((natDegree_mul_le ..).trans (Nat.add_le_add (by rw [natDegree_X_pow]) (t _ u j))) (t _ v k))

def compareP (a b : K) (i j k r : ℕ) :=
    C a * term K (i - k) (j - r) (r - j) - C b * term K (k - i) (r - j) (j - r)

theorem cmp_degree (a b : K) (hi : i ≤ B) (hj : j ≤ B) (hk : k ≤ B) (hr : r ≤ B) :
    (compareP a b (i + r) (i + j) (k + j) (k + r)).natDegree ≤ 2 * B := by
  unfold compareP
  apply (natDegree_sub_le ..).trans
  apply max_le
  all_goals
    apply (natDegree_C_mul_le ..).trans
    apply (term_degree ..).trans
    omega

theorem cmp_ne (h2 : (2 : K) ≠ 0) (ha : a ≠ 0) (hb : b ≠ 0)
    (h : i ≠ k ∨ j ≠ r) : compareP a b i j k r ≠ 0 := by
  intro e
  have u := congrArg (eval (0 : K)) e
  have v := congrArg (eval (1 : K)) e
  simp only [compareP, term, eval_sub, eval_add, eval_mul, eval_C, eval_X, eval_pow, eval_one,
    eval_zero, sub_zero, add_zero, one_pow, mul_one, sub_self, show (1 : K) + 1 = 2 by ring] at u v
  rcases lt_trichotomy i k with m|m|m
  · simp [Nat.sub_eq_zero_of_le m.le, zero_pow (by omega : k - i ≠ 0), ha] at u
  · subst k
    rcases lt_or_gt_of_ne (h.resolve_left (not_not.mpr rfl)) with t|t
    · simp [Nat.sub_eq_zero_of_le t.le, zero_pow (by omega : r - j ≠ 0), ha, h2] at v
    · simp [Nat.sub_eq_zero_of_le t.le, zero_pow (by omega : j - r ≠ 0), hb, h2] at v
  · simp [Nat.sub_eq_zero_of_le m.le, zero_pow (by omega : i - k ≠ 0), hb] at u

end Fault.Lattice.Cross

/- The trace parameter sends a short multiplicative relation to an ordinary polynomial equation. -/
namespace Fault.Lattice.Cross
open Polynomial Finset

variable {K : Type} [Field K] {i j k r : ℕ} {z a b x y : K}

def slope (z : K) := (1 - z) / (1 + z)

theorem cmp_eval (nz : z ≠ 0) (na : 1 - z ≠ 0) (nb : 1 + z ≠ 0)
    (e : a * z^i * slope z^j = b * z^k * slope z^r) : (compareP a b i j k r).eval z = 0 := by
  simp only [compareP, term, eval_sub, eval_add, eval_mul, eval_C, eval_X, eval_pow, eval_one,
    sub_eq_zero]
  have w := mul_ne_zero (mul_ne_zero (pow_ne_zero (min i k) nz)
    (pow_ne_zero (min j r) na)) (pow_ne_zero (min j r) nb)
  apply mul_right_cancel₀ w
  have d (x y : ℕ) : x - y + min x y = x := by omega
  have h (a b c d e f g : K) :
      a * (b * c * d) * (e * f * g) = a * (b * e) * (c * f) * (d * g) := by ring
  rw [h, h, ← pow_add, ← pow_add, ← pow_add, ← pow_add, ← pow_add, ← pow_add, d, d,
    min_comm i k, min_comm j r, d, d]
  rw [slope, div_pow, div_pow, ← mul_div_assoc, ← mul_div_assoc] at e
  exact (div_eq_div_iff (pow_ne_zero _ nb) (pow_ne_zero _ nb)).mp e

theorem ratio (nz : z ≠ 0) (rx : x = left z) (ry : y = right z)
    (e : x^i * y^j = a * (x^k * y^r)) :
    (-1 : K)^j * z^(i + r) * slope z^(i + j) =
      (a * (-1)^r) * z^(k + j) * slope z^(k + r) := by
  have u : x = z * slope z := by rw [rx, left, slope, mul_div_assoc]
  have v : y * z = -(slope z) := by
    rw [ry, right, slope, mul_comm z (1 + z), ← div_div, div_mul_cancel₀ _ nz, neg_div]
  have t (i j r : ℕ) :
      x^i * y^j * z^(j + r) = (-1 : K)^j * z^(i + r) * slope z^(i + j) := by
    rw [pow_add, pow_add, pow_add]
    have s : y^j * z^j = (-1 : K)^j * slope z^j := by rw [← mul_pow, v, ← neg_one_mul, mul_pow]
    rw [u, mul_pow]
    linear_combination (z^i * slope z^i * z^r) * s
  rw [← t i j r, mul_assoc a, mul_assoc a, ← t k r j, add_comm r j, e, mul_assoc]

end Fault.Lattice.Cross

/- Compression of every nonconstant pair, at any relative conductor and in any field of odd prime
characteristic. -/
namespace Fault.Lattice.Cross
open Polynomial Finset

variable {K : Type} [Field K] {x y : K} {p d m n B : ℕ} [CharP K p] [Fact p.Prime]

theorem repeat_at {z : K} {P : K[X]} (h : P ≠ 0) (deg : P.natDegree ≤ 2 * B)
    (roots : ∀ i : ℕ, P.eval (iterateFrobenius K p (d * i) z) = 0) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 2 * B ∧ iterateFrobenius K p (d * k) z = z := by
  classical
  by_contra b
  let w (i : ℕ) := iterateFrobenius K p (d * i) z
  have inj : Set.InjOn w ↑(range (2 * B + 1)) := by
    intro i hi j hj t
    simp only [mem_coe, mem_range] at hi hj
    rcases lt_trichotomy i j with h|h|h
    · exact (b ⟨j - i, by omega, by omega, cycle_gap h.le t⟩).elim
    · exact h
    · exact (b ⟨i - j, by omega, by omega, cycle_gap h.le t.symm⟩).elim
  have c := count_zeros P h (fun i _ => roots i) inj
  rw [card_range] at c
  exact Nat.not_succ_le_self _ (c.trans deg)

/-- If x^m and y^m both have order dividing n, and all m-th roots
are fixed by the d-th Frobenius, the pair has orbit of length at most
twice the integer square root of n over that subfield. -/
theorem compress (hp : 2 < p) (hm : 0 < m) (hn : 0 < n) (hd : m ∣ p^d - 1)
    (hB : n < (B + 1) * (B + 1)) (hx : (x^m)^n = 1) (hy : (y^m)^n = 1)
    (ne : x ≠ 1 ∨ y ≠ 1) (e : omegaPair x + omegaPair y = 4) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 2 * B ∧ x^(p^(d * k) - 1) = 1 ∧ y^(p^(d * k) - 1) = 1 := by
  have nx : x ≠ 0 := power_unit (mul_pos hm hn) (by rwa [pow_mul])
  have ny : y ≠ 0 := power_unit (mul_pos hm hn) (by rwa [pow_mul])
  have h2 : (2 : K) ≠ 0 := by exact_mod_cast (show ((2 : ℕ) : K) ≠ 0 from
    mt (CharP.cast_eq_zero_iff K p 2).mp (Nat.not_dvd_of_pos_of_lt (by decide) hp))
  obtain ⟨z, nz, na, nb, rx, ry⟩ := param h2 nx ny ne e
  obtain ⟨i, j, k, r, hi, hj, hk, hr, q, l⟩ := box hn hB hx hy
  let a := x^i * y^j / (x^k * y^r)
  have u : x^k * y^r ≠ 0 := mul_ne_zero (pow_ne_zero _ nx) (pow_ne_zero _ ny)
  have v : a ≠ 0 := div_ne_zero (mul_ne_zero (pow_ne_zero _ nx) (pow_ne_zero _ ny)) u
  have ha : a^m = 1 := by
    unfold a
    rw [div_pow, div_eq_iff (pow_ne_zero m u), one_mul, mul_pow, mul_pow]
    simpa only [← pow_mul, mul_comm m] using l
  have hp' : a^(p^d) = a := pin (one_if_multiple ha hd)
  have g := ratio (i := i) (j := j) (k := k) (r := r) (a := a) nz rx ry
    (div_mul_cancel₀ _ u).symm
  have gn : i + r ≠ k + j ∨ i + j ≠ k + r := by
    by_contra! w
    exact q (Prod.ext (by simp only; omega) (by simp only; omega))
  have nx' : (-1 : K) ≠ 0 := neg_ne_zero.mpr one_ne_zero
  have f := cmp_ne h2 (pow_ne_zero j nx') (mul_ne_zero v (pow_ne_zero r nx')) gn
  have root (w : ℕ) : (compareP ((-1 : K)^j) (a * (-1)^r) (i + r) (i + j) (k + j) (k + r)).eval
      (iterateFrobenius K p (d * w) z) = 0 := by
    let F := iterateFrobenius K p (d * w)
    have c := congrArg F g
    have aw : F a = a := iterate_fix a hp' w
    simp only [slope, map_div₀, _root_.map_mul, _root_.map_pow, _root_.map_one,
      _root_.map_neg, _root_.map_sub, _root_.map_add, aw] at c
    exact cmp_eval ((_root_.map_ne_zero F).mpr nz) (by simpa using (_root_.map_ne_zero F).mpr na)
      (by simpa using (_root_.map_ne_zero F).mpr nb) c
  obtain ⟨w, s, t, o⟩ := repeat_at f (cmp_degree _ _ hi hj hk hr) root
  refine ⟨w, s, t, period_dvd nx ?_, period_dvd ny ?_⟩
  · simp only [rx, left, map_div₀, _root_.map_mul, _root_.map_add, _root_.map_one, _root_.map_sub, o]
  · simp only [ry, right, map_div₀, _root_.map_mul, _root_.map_add, _root_.map_one,
      _root_.map_sub, _root_.map_neg, o]

end Fault.Lattice.Cross

/- Every extra resonance supplies a divisor on which the order is small, even relative to any factor,
with an additional five-field restriction. -/
namespace Fault.Lattice.Cross
open Finset

variable {K : Type} [Field K] {p N u v : ℕ} {x y : K}

def joint (N : ℕ) (x y : K) := Nat.lcm (orderOf (x^(2 * N))) (orderOf (y^(2 * N)))

theorem joint_iff {k : ℕ} :
    joint N x y ∣ k ↔ (x^(2 * N))^k = 1 ∧ (y^(2 * N))^k = 1 := by
  unfold joint
  simp only [← orderOf_dvd_iff_pow_eq_one]
  exact ⟨fun h => ⟨(Nat.dvd_lcm_left ..).trans h, (Nat.dvd_lcm_right ..).trans h⟩,
    fun h => Nat.lcm_dvd h.1 h.2⟩

theorem joint_le {k : ℕ} (h : x^k = 1 ∧ y^k = 1) : joint N x y ∣ k := by
  rw [joint_iff, ← pow_mul, ← pow_mul, mul_comm (2 * N), pow_mul x k, pow_mul y k]
  simp only [h.1, h.2, one_pow, and_self]

structure Obstacle (N p v : ℕ) : Prop where
  extra : 1 < v
  narrow : ∀ q w d, v = q * w → 2 * N * w ∣ p^d - 1 →
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 2 * q.sqrt ∧ v ∣ p^(d * k) - 1
  dichotomy : ∀ a b, 2 * N * v ∣ (p^a - 1) * (p^b - 1) →
    (v ∣ p^a - 1 ∨ ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 ∧ v ∣ p^(b * k) - 1)
  fails : ¬Gate N p v

theorem obstacle [CharP K p] (hp : p.Prime) (l : 4 < p) (hN : 0 < N) (hu : 0 < u)
    (hx : x^(2 * (N * u)) = 1) (hy : y^(2 * (N * u)) = 1)
    (h : x^(N * u) = -1 ∨ y^(N * u) = -1)
    (e : omegaPair x + omegaPair y = 4) (ne : ¬(x^(2 * N) = 1 ∧ y^(2 * N) = 1)) :
    ∃ v, v ∣ u ∧ Obstacle N p v := by
  letI : Fact p.Prime := ⟨hp⟩
  let v := joint N x y
  have dv : v ∣ u := joint_iff.mpr (by rw [← pow_mul, ← pow_mul, mul_assoc]; exact ⟨hx, hy⟩)
  have hv := Nat.pos_of_dvd_of_pos dv hu
  have v1 : 1 < v := by
    have z : v ≠ 1 := by
      intro q
      have t := joint_iff.mp (show joint N x y ∣ 1 by change v ∣ 1; rw [q])
      exact ne (by simpa using t)
    omega
  have vv : (x^(2 * N))^v = 1 ∧ (y^(2 * N))^v = 1 := joint_iff.mp (dvd_refl _)
  have w := vv
  rw [← pow_mul, ← pow_mul] at w
  have neq : x ≠ 1 ∨ y ≠ 1 := by
    by_contra! r
    exact ne (by simp [r.1, r.2])
  refine ⟨v, dv, v1, ?_, ?_, ?_⟩
  · intro q r d f hd
    have hq := Nat.pos_of_dvd_of_pos (show q ∣ v by rw [f]; exact dvd_mul_right ..) hv
    have hr := Nat.pos_of_dvd_of_pos (show r ∣ v by rw [f]; exact dvd_mul_left ..) hv
    have g : (x^(2 * N * r))^q = 1 ∧ (y^(2 * N * r))^q = 1 := by
      rw [← pow_mul, ← pow_mul, mul_assoc, mul_comm r q, ← f]
      exact w
    obtain ⟨k, s, t, a⟩ := compress (by omega : 2 < p) (by positivity) hq hd
      (Nat.lt_succ_sqrt q) g.1 g.2 neq e
    exact ⟨k, s, t, joint_le a⟩
  · intro a b d
    rcases split l (by positivity) d w.1 w.2 e with t|⟨k, r, s, t⟩
    · exact .inl (joint_le t)
    exact .inr ⟨k, r, s, joint_le t⟩
  · intro f
    have z : (2 : K) ≠ 0 := by exact_mod_cast (show ((2 : ℕ) : K) ≠ 0 from
      mt (CharP.cast_eq_zero_iff K p 2).mp (Nat.not_dvd_of_pos_of_lt (by decide) (by omega)))
    apply ne
    apply f.confined x y (by rw [← mul_assoc]; exact w.1) (by rw [← mul_assoc]; exact w.2) _ e
    obtain ⟨r, hr⟩ := dv
    rw [hr] at h
    exact h.imp (propagate_minus z w.1) (propagate_minus z w.2)

end Fault.Lattice.Cross
