import GridFault.Families.Extension

/-!
# Reduction by reflection at the prime 119297

The odd multiplier need only have a small common divisor with p^4 - 1.
In the application below the divisor is three, handled by Uniform.cubic.
-/

noncomputable section

namespace Fault.Lattice.Prime119297

theorem prime : Nat.Prime 119297 := by
  have h : ∀ t : ℕ, t < 346 → 2 ≤ t → ¬t ∣ 119297 := by decide +kernel
  apply Nat.prime_def_le_sqrt.mpr
  exact ⟨by decide, fun m l k => h m (lt_of_le_of_lt k (Nat.sqrt_lt.mpr (by decide))) l⟩

theorem gate : Gate 128 119297 3 := Uniform.cubic prime

end Fault.Lattice.Prime119297

/- Reflect the odd part and retain the small common divisor instead of requiring it to be one. -/
namespace Fault.Lattice.Reflection
open Cross

variable {K : Type} [Field K] {N p u v d : ℕ} {a X : K}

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

private theorem reduce [CharP K p] (g : Gate N p v) (o : Odd u)
    (cop : u.Coprime (2 * N)) (t : u ∣ p^d + 1) (cut : Nat.gcd u (p^4 - 1) ∣ v)
    (x y : K) (hx : x^(2 * (N * u)) = 1) (hy : y^(2 * (N * u)) = 1)
    (w : x^(N * u) = -1) (e : omegaPair x + omegaPair y = 4) :
    x^(2 * N) = 1 ∧ y^(2 * N) = 1 := by
  letI : Fact p.Prime := ⟨g.prime⟩
  have h := o.pos
  have hn := g.room
  have ns : 0 < 2 * N := by positivity
  have nz : 0 < 2 * (N * u) := by positivity
  have l : 2 * N ∣ p^1 - 1 := by rw [pow_one]; exact g.split
  have p2 : (2 : K) ≠ 0 := by
    have q : ¬ p ∣ 2 := Nat.not_dvd_of_pos_of_lt (by decide) (by have := g.large; omega)
    exact_mod_cast (show ((2 : ℕ) : K) ≠ 0 from mt (CharP.cast_eq_zero_iff K p 2).mp q)
  have p4 : (4 : K) ≠ 0 := by rw [show (4 : K) = 2 * 2 by ring]; exact mul_ne_zero p2 p2
  have xp := power_unit nz hx
  have yp := power_unit nz hy
  rw [← mul_assoc] at hx hy
  obtain ⟨a, X, ha, hX, rfl⟩ := halves cop.symm xp hx
  obtain ⟨b, Y, hb, hY, rfl⟩ := halves cop.symm yp hy
  have aa := pin (p := p) (b := 1) (one_if_multiple ha l)
  have bb := pin (p := p) (b := 1) (one_if_multiple hb l)
  have nx := power_unit h hX
  have ny := power_unit h hY
  rw [← one_mul d] at t
  have z := congrArg (iterateFrobenius K p (1 * d)) e
  simp only [omegaPair, map_add, map_mul, map_inv₀, map_ofNat, iterate_fix _ aa, iterate_fix _ bb,
    invert hX t nx, invert hY t ny] at z
  have q := no_fourth g.factor p2 w hX
  let σ := iterateFrobenius K p 1
  obtain ⟨c, f⟩ := solve_inversions (σ := σ) (a := a) (b := b) aa bb p4 q
    (power_unit ns ha) (power_unit ns hb) nx ny e z
  have drop (s : K) (m : s^u = 1) (l : σ (σ (σ (σ s))) = s) : s^v = 1 := by
    have b : s^((p^1)^4) = s := by
      rw [show (p^1)^4 = (p^1) * (p^1) * (p^1) * (p^1) by ring, pow_mul, pow_mul, pow_mul]
      exact l
    have a : s^((p^1)^4 - 1) = 1 := by
      apply mul_right_cancel₀ (power_unit h m)
      rw [← pow_succ, Nat.sub_add_cancel (Nat.one_le_pow 4 _ (pow_pos g.prime.pos 1)), b, one_mul]
    have u := pow_gcd_eq_one s m a
    rw [pow_one] at u
    exact one_if_multiple u cut
  have r : (a * X)^(2 * N * v) = 1 := by
    rw [mul_pow, pow_mul, ha, one_pow, pow_mul', drop X hX c, one_pow, one_mul]
  have s : (b * Y)^(2 * N * v) = 1 := by
    rw [mul_pow, pow_mul, hb, one_pow, pow_mul', drop Y hY f, one_pow, one_mul]
  apply g.confined _ _ (by rwa [← mul_assoc]) (by rwa [← mul_assoc]) _ e
  left
  apply propagate_minus (l := u) p2 r
  rw [mul_comm v u, ← mul_assoc, pow_mul, w, g.odd.neg_one_pow]

theorem descend (g : Gate N p v) (o : Odd u) (nd : ¬p ∣ u)
    (cop : u.Coprime (2 * N)) (t : u ∣ p^d + 1) (cut : Nat.gcd u (p^4 - 1) ∣ v) :
    Gate N p u := by
  refine ⟨g.prime, g.large, g.factor, g.split, o, nd, ?_⟩
  intro L _ _ x y hx hy w e
  rcases w with w|w
  · exact reduce g o cop t cut x y hx hy w e
  exact (reduce g o cop t cut y x hy hx w ((add_comm _ _).trans e)).symm

end Fault.Lattice.Reflection

namespace Fault.Grid
open Lattice Lattice.Base Lattice.Base.N128

theorem grid128_prime119297 {m u : ℕ} (n : m + 2 = 128 * u) (g : Gate 128 119297 u) : Claim m :=
  from_single (to_green exact_grid)
    (simple_case g.prime (by decide +kernel) fun i j => (residues i j).2.1) n g

end Fault.Grid
