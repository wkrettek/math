import GridFault.Arithmetic.Orders
import GridFault.Families.Small

/-!
# Checking a multiplier by divisors and extending a family
-/

noncomputable section

/- Arithmetic exclusion criteria for all wires and all admissible real severities under AB, AC, BD. -/
namespace Fault.Grid
open Arithmetic

open Lattice Lattice.Cross

variable {N p m u v : ℕ}

/-- Every failure of a spectral gate, and hence every physical failure
reached through it, produces the same purely arithmetic restrictions. -/
theorem gate_obstruction (hp : p.Prime) (l : 4 < p) (n : 4 ∣ N) (a : 2 * N ∣ p - 1)
    (h : Odd u) (t : ¬p ∣ u) (f : ¬ Gate N p u) :
    ∃ v, v ∣ u ∧ Obstacle N p v := by
  classical
  by_contra ne
  apply f
  refine ⟨hp, l, n, a, h, t, ?_⟩
  intro K _ _ x y hx hy w e
  by_contra bad
  have s := Nat.pos_of_dvd_of_pos a (by omega)
  exact ne (obstacle hp l (by omega) h.pos hx hy w e bad)

end Fault.Grid

/- Two independent arithmetic routes to the same physical conclusion. -/
namespace Fault.Grid
open Lattice Lattice.Base Lattice.Base.N128 Lattice.Cross

variable {m u p : ℕ}

/-- Either 257 or 19457 suffices on its own, under the corresponding confinement test. -/
theorem grid128_either (n : m + 2 = 128 * u) (h : p = 257 ∨ p = 19457)
    (q : Gate 128 p u) : Claim m := by
  rcases h with rfl | rfl
  · exact grid128_gate257 n q
  exact grid128_gate n q

end Fault.Grid

/- Every successful test admits arbitrarily large new prime factors with all their powers. -/
namespace Fault.Lattice.Scale
open Cross

variable {N p u v d : ℕ}

theorem adjoin (g : Gate N p u) (_hd : 0 < d) (l : 2 * (N * u) ∣ p^d - 1)
    (r : Prime19457.Compatible (N * u) (p^d) v) : Gate N p (u * v) := by
  have m : v.Coprime (2 * N * u) := by rw [mul_assoc]; exact r.2.1
  obtain ⟨k, _, t⟩ := r.2.2.2
  rw [← pow_mul] at t
  have a : v.Coprime (p^4 - 1) := by
    apply Nat.Coprime.of_dvd_right _ r.2.2.1
    rw [← pow_mul, mul_comm d, pow_mul]
    exact power_period (pow_pos g.prime.pos _) (dvd_refl _) _
  have x : Orders N p v :=
    ⟨g.prime, g.large, g.factor, g.split, (Nat.coprime_mul_iff_right.mp m).1, a, _, t⟩
  rw [← mul_assoc] at l
  exact Block.gate (d := d) ⟨g, x, m.symm, l, r.2.2.1, _, by
    rw [pow_mul]; exact power_period (pow_pos g.prime.pos _) l _, t⟩

end Fault.Lattice.Scale

/- Control the splitting degree as earlier exponents grow without bound. -/
namespace Fault.Lattice.Scale
open Finset

variable {p w q e d r : ℕ}

theorem boost {z : ℤ} (h : (w : ℤ) ∣ z - 1) (k : ℕ) :
    (w : ℤ)^(k + 1) ∣ z^(w^k) - 1 := by
  induction k with
  | zero => simpa using h
  | succ k ih =>
    have l : (w : ℤ) ∣ ∑ i ∈ range w, (z^(w^k))^i := by
      have q : (w : ℤ) ∣ ∑ i ∈ range w, ((z^(w^k))^i - 1) := by
        apply dvd_sum
        intro i _
        rw [← pow_mul, ← mul_geom_sum]
        exact dvd_mul_of_dvd_left h _
      rw [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, mul_one] at q
      simpa using dvd_add q (dvd_refl (w : ℤ))
    rw [pow_succ (w : ℤ), pow_succ w, pow_mul, ← mul_geom_sum (z^(w^k)) w]
    exact mul_dvd_mul ih l

theorem period (hp : 0 < p) (t : w ∣ p^d - 1) (k : ℕ) : w^k ∣ p^(d * w^k) - 1 := by
  have h : (w : ℤ) ∣ (p : ℤ)^d - 1 := by
    have s := Int.natCast_dvd_natCast.mpr t
    rw [Int.natCast_sub (Nat.one_le_pow _ _ hp)] at s
    simpa using s
  have v := (pow_dvd_pow (w : ℤ) (Nat.le_succ k)).trans (boost h k)
  rw [← pow_mul] at v
  apply Int.natCast_dvd_natCast.mp
  rw [Int.natCast_sub (Nat.one_le_pow _ _ hp)]
  simpa using v

theorem test_short (hq : q.Prime) (hp : 1 < p) (avoid : ¬q ∣ p^2 - 1)
    (e2 : e.Coprime (2 * r)) (t : q ∣ p^e + 1) : q.Coprime ((p^r)^4 - 1) := by
  letI : Fact q.Prime := ⟨hq⟩
  have a : (p : ZMod q)^e = -1 := by
    have h := (CharP.cast_eq_zero_iff (ZMod q) q _).mpr t
    simpa using (eq_neg_of_add_eq_zero_left (by simpa using h : (p : ZMod q)^e + 1 = 0))
  apply hq.coprime_iff_not_dvd.mpr
  intro k
  have b := (CharP.cast_eq_zero_iff (ZMod q) q _).mpr k
  rw [Nat.cast_sub (Nat.one_le_pow _ _ (by positivity)), sub_eq_zero, Nat.cast_one,
    Nat.cast_pow, Nat.cast_pow, ← pow_mul] at b
  have c : (p : ZMod q)^(2 * e) = 1 := by rw [mul_comm, pow_mul, a]; norm_num
  have f := pow_gcd_eq_one _ c b
  rw [show r * 4 = 2 * (2 * r) by ring, Nat.gcd_mul_left, e2.gcd_eq_one, mul_one] at f
  have z : q ∣ p^2 - 1 := by
    apply (CharP.cast_eq_zero_iff (ZMod q) q _).mp
    rw [Nat.cast_sub (Nat.one_le_pow _ _ (by omega)), Nat.cast_pow, Nat.cast_one, f, sub_self]
  exact avoid z

theorem no_short (hq : q.Prime) (hp : 1 < p) (large : p^4 < q)
    (e2 : e.Coprime (2 * r)) (t : q ∣ p^e + 1) : q.Coprime ((p^r)^4 - 1) := by
  refine test_short hq hp ?_ e2 t
  intro z
  have l := Nat.pow_lt_pow_right hp (by decide : 2 < 4)
  have y := Nat.one_lt_pow (by decide : (2 : ℕ) ≠ 0) hp
  exact Nat.not_dvd_of_pos_of_lt (by omega : 0 < p^2 - 1) (by omega) z

end Fault.Lattice.Scale

/- Add a fresh prime without fixing any earlier exponents. The old multiplier need only pass its own
confinement test. -/
namespace Fault.Lattice.Scale
open Cross

variable {N p w : ℕ}

/-- A single prime works simultaneously for all successful previous products
whose prime factors belong to a prescribed finite pool, at all exponents. -/
theorem pool (hp : p.Prime) (hN : 0 < N) (o : Odd w) (c : w.Coprime (2 * N)) (a : p.Coprime w)
    (B : ℕ) : ∃ q, B < q ∧ w < q ∧ q.Prime ∧ ∀ (u k : ℕ), u ∣ w^k → Gate N p u →
      ∀ j, Gate N p (u * q^j) := by
  let d := w.totient
  have hw := o.pos
  have hd : 0 < d := Nat.totient_pos.mpr hw
  have b : w ∣ p^d - 1 := (Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ hp.pos)).mp
    (Nat.ModEq.pow_totient a).symm
  have big := Nat.one_lt_pow hd.ne' hp.one_lt
  obtain ⟨e, t, he⟩ := Nat.exists_infinite_primes (B + 2 * N + 2 * w + (p^d)^4 + 3)
  have oe := he.odd_of_ne_two (by omega)
  obtain ⟨q, hq, l, z⟩ := Prime19457.large_factor (p^d) he oe big
  refine ⟨q, by omega, by omega, hq, ?_⟩
  intro u k v g j
  have f : 2 * (N * u) ∣ p^(d * w^k) - 1 := by
    rw [← mul_assoc]
    have cu : u.Coprime (2 * N) := Nat.Coprime.of_dvd_left v (c.pow_left _)
    exact cu.symm.mul_dvd_of_dvd_of_dvd (power_period hp.pos g.split _) (v.trans (period hp.pos b k))
  have d1 : e.Coprime 2 := he.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by decide) (by omega))
  have d2 : e.Coprime w := he.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hw (by omega))
  have m1 : q.Coprime (2 * N) := hq.coprime_iff_not_dvd.mpr
    (Nat.not_dvd_of_pos_of_lt (by positivity) (by omega))
  have m2 : q.Coprime w := hq.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hw (by omega))
  have mp : q.Coprime (2 * (N * u)) := by
    rw [← mul_assoc, Nat.coprime_mul_iff_right]
    exact ⟨m1, Nat.Coprime.of_dvd_right v (m2.pow_right _)⟩
  have r : Prime19457.Compatible (N * u) (p^(d * w^k)) q := by
    rw [pow_mul]
    refine ⟨hq.odd_of_ne_two (by omega), mp, no_short hq big (by omega)
      (Nat.coprime_mul_iff_right.mpr ⟨d1, d2.pow_right _⟩) z, e, oe, ?_⟩
    rw [← pow_mul, mul_comm]
    exact Prime19457.extend z o.pow
  exact adjoin g (by positivity) f (r.power j)

end Fault.Lattice.Scale

/- Physical consequences of uniform extension and of the relative order test. -/
namespace Fault.Grid
open Lattice Lattice.Cross

variable {N p m u w : ℕ}

/-- All old exponents can vary even after the new prime is chosen. -/
theorem grid128_pool (h : p = 257 ∨ p = 19457) (o : Odd w) (s : ¬p ∣ w) (B : ℕ) :
    ∃ q, B < q ∧ w < q ∧ q.Prime ∧ ∀ u k, u ∣ w^k → Gate 128 p u →
      ∀ j, Gate 128 p (u * q^j) ∧ ∀ m, m + 2 = 128 * (u * q^j) → Claim m := by
  have hp : p.Prime := h.elim (fun t => t.symm ▸ Deep.prime257) (fun t => t.symm ▸ Prime19457.prime)
  have c : w.Coprime (2 * 128) := by
    rw [show 2 * 128 = 2^8 by decide]
    exact (Nat.coprime_two_right.mpr o).pow_right _
  obtain ⟨q, b, l, r, a⟩ := Scale.pool hp (by decide : 0 < 128) o c
    (hp.coprime_iff_not_dvd.mpr s) B
  exact ⟨q, b, l, r, fun u k v g j => ⟨a _ _ v g j, fun _ n => grid128_either n h (a _ _ v g j)⟩⟩

/-- A divisor-by-divisor sufficient condition using just arithmetic. -/
def Pass (N p u : ℕ) :=
  ¬p ∣ u ∧ ∀ v, v ∣ u → 1 < v →
    (v.Coprime (2 * N) ∧ v.Coprime (p^4 - 1) ∧ ∃ d, v ∣ p^d + 1) ∨
    (∃ q r d, v = q * r ∧ 2 * N * r ∣ p^d - 1 ∧ ∀ k, 1 ≤ k → k ≤ 2 * Nat.sqrt q → ¬v ∣ p^(d * k) - 1) ∨
    (∃ a b, 2 * N * v ∣ (p^a - 1) * (p^b - 1) ∧ ¬v ∣ p^a - 1 ∧ ∀ k, 1 ≤ k → k ≤ 4 → ¬v ∣ p^(b * k) - 1)

theorem Pass.gate (a : Pass N p u) (hp : p.Prime) (hl : 4 < p) (f : 4 ∣ N)
    (l : 2 * N ∣ p - 1) (o : Odd u) : Gate N p u := by
  by_contra ne
  obtain ⟨v, d, r⟩ := gate_obstruction hp hl f l o a.1 ne
  rcases a.2 v d r.extra with ⟨x, y, z⟩|⟨q, w, e, t, b, s⟩|⟨i, j, h, p, t⟩
  · exact r.fails (Orders.gate ⟨hp, hl, f, l, x, y, z⟩)
  · obtain ⟨k, a, b, c⟩ := r.narrow q w e t b
    exact s k a b c
  obtain ⟨k, a, b, c⟩ := (r.dichotomy i j h).resolve_left p
  exact t k a b c

/-- The same arithmetic check applies to three different valuations of the grid side. -/
theorem grid_divisor_test (o : Odd u)
    (h : (m + 2 = 32 * u ∧ Pass 32 193 u ∧ Pass 32 257 u) ∨
         (m + 2 = 64 * u ∧ Pass 64 641 u ∧ Pass 64 158209 u) ∨
         (m + 2 = 128 * u ∧ (Pass 128 257 u ∨ Pass 128 19457 u))) : Claim m := by
  rcases h with ⟨n, a, b⟩|⟨n, a, b⟩|⟨n, a|b⟩
  · apply small_gate n
    rintro _ (rfl|rfl)
    · exact a.gate prime193 (by decide) (by decide) (by decide) o
    exact b.gate Deep.prime257 (by decide) (by decide) (by decide) o
  · apply even_gate n
    rintro _ (rfl|rfl)
    · exact a.gate prime641 (by decide) (by decide) (by decide) o
    exact b.gate prime158209 (by decide) (by decide) (by decide) o
  · exact grid128_either n (.inl rfl) (a.gate Deep.prime257 (by decide) (by decide) (by decide) o)
  exact grid128_gate n (b.gate Prime19457.prime (by decide) (by decide) (by decide) o)

end Fault.Grid
