import GridFault.Arithmetic.Tile
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.NumberTheory.Multiplicity
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Tactic.LinearCombination

/-!
# Adjoining prime powers to a permitted multiplier
-/

noncomputable section

/- Two roots of prime order can be parametrized simultaneously using short exponents. -/
namespace Fault.Lattice

open Arithmetic Finset

open Polynomial
variable {K : Type} [Field K] {l B i j : ℕ} {z a b : K}

theorem count_zeros {α : Type} {s : Finset α} {f : α → K} (P : K[X]) (h : P ≠ 0)
    (zero : ∀ x ∈ s, P.eval (f x) = 0) (inj : Set.InjOn f ↑s) :
    s.card ≤ P.natDegree := by
  classical
  apply le_trans (card_le_card_of_injOn (s := s) (t := P.roots.toFinset) f _ inj)
    ((Multiset.toFinset_card_le _).trans (card_roots' _))
  intro x hx
  exact Multiset.mem_toFinset.mpr ((mem_roots h).mpr (zero x hx))

end Fault.Lattice

/- A purely arithmetic test, iterated over any number of prime factors. -/
namespace Fault.Lattice

open Arithmetic Finset

variable {K : Type} [Field K] {N l p u f B : ℕ}

theorem propagate_minus {x : K} (hp : (2 : K) ≠ 0) (h : x^((2 * N) * u) = 1)
    (e : x^(N * (u * l)) = -1) : x^(N * u) = -1 := by
  have t : (x^(N * u))^2 = 1 := by rw [← pow_mul, show N * u * 2 = (2 * N) * u by ring, h]
  rcases sq_eq_one_iff.mp t with r|r
  · rw [← mul_assoc, pow_mul, r, one_pow] at e
    exact (hp (by rw [show (2 : K) = 1 + 1 by ring, ← sub_neg_eq_add, ← e, sub_self])).elim
  · exact r

end Fault.Lattice

/- Combining inversion tests when their exponents have different powers of two. -/
namespace Fault.Lattice

open Arithmetic Finset

variable {K : Type} [Field K] {N u v p d : ℕ}

structure Block (N p u v d : ℕ) : Prop where
  left : Gate N p u
  right : Orders N p v
  coprime : ((2 * N) * u).Coprime v
  fix : (2 * N) * u ∣ p^d - 1
  thin : v.Coprime ((p^d)^4 - 1)
  reflection : ∃ f, (2 * N) * u ∣ p^f - 1 ∧ v ∣ p^f + 1

theorem old_fix [CharP K p] [Fact p.Prime] {x : K}
    (e : x^((2 * N) * u) = 1) (h : (2 * N) * u ∣ p^d - 1) : iterateFrobenius K p d x = x := by
  change x^(p^d) = x
  have t := Nat.one_le_pow d p (Fact.out : p.Prime).pos
  conv_lhs => rhs; rw [← Nat.sub_add_cancel t]
  rw [pow_succ, one_if_multiple e h, one_mul]

theorem Block.drop [CharP K p] [Fact p.Prime] (g : Block N p u v d)
    {x : K} (e : x^v = 1) (nz : x ≠ 0) (h : let s := iterateFrobenius K p d;
      s (s (s (s x))) = x) : x = 1 := by
  have q := Nat.one_le_pow d p g.left.prime.pos
  have t : x^((p^d)^4 - 1) = 1 := by
    apply mul_right_cancel₀ nz
    rw [← pow_succ, Nat.sub_add_cancel (Nat.one_le_pow 4 _ (by omega)),
      show (p^d)^4 = p^d * p^d * p^d * p^d by ring, pow_mul, pow_mul, pow_mul, one_mul]
    exact h
  have z := pow_gcd_eq_one x e t
  rwa [g.thin.gcd_eq_one, pow_one] at z

theorem Block.prune [CharP K p] (g : Block N p u v d) (x y : K)
    (hx : x^((2 * N) * u * v) = 1) (hy : y^((2 * N) * u * v) = 1)
    (s : x^(N * (u * v)) = -1)
    (e : omegaPair x + omegaPair y = 4) :
    x^((2 * N) * u) = 1 ∧ y^((2 * N) * u) = 1 := by
  letI : Fact p.Prime := ⟨g.left.prime⟩
  have p2 : (2 : K) ≠ 0 := by
    have q : ¬ p ∣ 2 := Nat.not_dvd_of_pos_of_lt (by decide) (by have := g.left.large; omega)
    exact_mod_cast (show ((2 : ℕ) : K) ≠ 0 from mt (CharP.cast_eq_zero_iff K p 2).mp q)
  have p4 : (4 : K) ≠ 0 := by rw [show (4 : K) = 2 * 2 by ring]; exact mul_ne_zero p2 p2
  have hu : 0 < (2 * N) * u := by have := g.left.pos; have h := g.left.room; positivity
  have hv := g.right.pos
  have hn := mul_pos hu hv
  obtain ⟨a, U, ha, hU, rfl⟩ := halves g.coprime (power_unit hn hx) hx
  obtain ⟨b, V, hb, hV, rfl⟩ := halves g.coprime (power_unit hn hy) hy
  have aa : a^4 ≠ 1 := by
    intro w
    have t : a^(N * (u * v)) = 1 := one_if_multiple w (dvd_mul_of_dvd_left g.left.factor _)
    rw [mul_pow, t, one_mul, ← mul_assoc, pow_mul', hU, one_pow] at s
    exact p2 (by rw [show (2 : K) = 1 + 1 by ring, ← sub_neg_eq_add, ← s, sub_self])
  have nu := power_unit hv hU
  have nv := power_unit hv hV
  obtain ⟨f, hf, hi⟩ := g.reflection
  have inv (c : K) (t : c^v = 1) : iterateFrobenius K p f c = c⁻¹ := by
    apply mul_right_cancel₀ (power_unit hv t)
    change c^(p^f) * c = _
    rw [← pow_succ, one_if_multiple t hi, inv_mul_cancel₀ (power_unit hv t)]
  have t := congrArg (iterateFrobenius K p f) e
  simp only [omegaPair, map_add, map_mul, map_inv₀, map_ofNat, old_fix ha hf, old_fix hb hf,
    inv _ hU, inv _ hV] at t
  obtain ⟨j, k⟩ := solve_inversions (σ := iterateFrobenius K p d)
    (old_fix ha g.fix) (old_fix hb g.fix) p4 aa (power_unit hu ha)
    (power_unit hu hb) nu nv e t
  rw [g.drop hU nu j, g.drop hV nv k, mul_one, mul_one]
  exact ⟨ha, hb⟩

theorem Block.gate (g : Block N p u v d) : Gate N p (u * v) := by
  refine ⟨g.left.prime, g.left.large, g.left.factor, g.left.split, g.left.odd.mul g.right.odd,
    fun h => (g.left.prime.dvd_mul.mp h).elim g.left.not_div g.right.not_div, ?_⟩
  intro L _ _ x y hx hy h e
  have p2 : (2 : L) ≠ 0 := by
    have q : ¬ p ∣ 2 := Nat.not_dvd_of_pos_of_lt (by decide) (by have := g.left.large; omega)
    exact_mod_cast (show ((2 : ℕ) : L) ≠ 0 from mt (CharP.cast_eq_zero_iff L p 2).mp q)
  rw [show 2 * (N * (u * v)) = (2 * N) * u * v by ring] at hx hy
  have t : x^((2 * N) * u) = 1 ∧ y^((2 * N) * u) = 1 := by
    rcases h with r|r
    · exact g.prune x y hx hy r e
    · exact (g.prune y x hy hx r ((add_comm _ _).trans e)).symm
  exact g.left.confined _ _ (by rw [show 2 * (N * u) = (2 * N) * u by ring, t.1])
    (by rw [show 2 * (N * u) = (2 * N) * u by ring, t.2])
    (h.imp (propagate_minus p2 t.1) (propagate_minus p2 t.2)) e

end Fault.Lattice

/- The two arithmetic families can be combined, with four independent exponents. -/
namespace Fault.Lattice

open Arithmetic Finset

variable {p u A : ℕ}

theorem power_period {r q : ℕ} (h : 0 < q) (t : r ∣ q - 1) (a : ℕ) : r ∣ q^a - 1 := by
  have b := (Nat.modEq_iff_dvd' h).mpr t
  apply (Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ h)).mp
  simpa using b.pow a

theorem fix_pair (h : Orders 64 p u) (t : u ∣ p^A + 1) : 128 * u ∣ p^(2 * A) - 1 := by
  have q : 0 < p^A := pow_pos h.prime.pos _
  rw [mul_comm 2 A, pow_mul]
  have e : (p^A)^2 - 1 = (p^A + 1) * (p^A - 1) := by
    obtain ⟨k, w⟩ : ∃ k, p^A = k + 1 := ⟨p^A - 1, by omega⟩
    rw [w, Nat.add_sub_cancel, show (k + 1)^2 = (k + 1 + 1) * k + 1 by ring, Nat.add_sub_cancel]
  rw [e]
  exact h.unit.symm.mul_dvd_of_dvd_of_dvd
    (dvd_mul_of_dvd_right (power_period h.prime.pos h.split _) _) (dvd_mul_of_dvd_left t _)

theorem with_seventeen (h : Orders 64 p u) (b : Both p) (t : u ∣ p^A + 1) (o : Odd A)
    (a : ℕ) : Gate 64 p (u * 17^a) := by
  have per := fix_pair h t
  have x : 17 ∣ p^8 + 1 := by rcases b with rfl|rfl <;> decide
  have q : 17 ∣ (p^(2 * A))^4 + 1 := by
    rw [← pow_mul, show 2 * A * 4 = 8 * A by ring, pow_mul]
    exact dvd_trans x (by simpa only [one_pow] using o.nat_add_dvd_pow_add_pow (p^8) 1)
  have thin : (17^a).Coprime ((p^(2 * A))^4 - 1) := by
    apply Nat.Coprime.pow_left
    apply (show Nat.Prime 17 by decide).coprime_iff_not_dvd.mpr
    have hn : 0 < (p^(2 * A))^4 := pow_pos (pow_pos h.prime.pos _) _
    omega
  have c := (thin.of_dvd_right (power_period (pow_pos h.prime.pos _) per 4)).symm
  apply Block.gate (d := 2 * A) (N := 64)
  refine ⟨h.gate, first_orders a p b, c, per, thin, 8 * 17^a * A, ?_, ?_⟩
  · rw [show 8 * 17^a * A = 2 * A * (4 * 17^a) by ring, pow_mul]
    exact power_period (pow_pos h.prime.pos _) per _
  · rw [pow_mul]
    have v := lift_reflection (Nat.odd_iff.mpr (by decide : 17 % 2 = 1)) x (dvd_refl (17^a))
    exact dvd_trans v (by simpa only [one_pow] using
      o.nat_add_dvd_pow_add_pow (p^(8 * 17^a)) 1)

theorem combined (a b c d : ℕ) (p : ℕ) (h : Both p) :
    Gate 64 p (19^a * 23^b * 43^c * 17^d) := by
  have l : 19^a * 23^b * 43^c ∣ 18791^(a + b + c) := by
    rw [pow_add, pow_add]
    exact mul_dvd_mul (mul_dvd_mul (pow_dvd_pow_of_dvd (by decide) _)
      (pow_dvd_pow_of_dvd (by decide) _)) (pow_dvd_pow_of_dvd (by decide) _)
  have o : Odd 18791 := Nat.odd_iff.mpr (by decide)
  have z : 18791 ∣ p^693 + 1 := by rcases h with rfl|rfl <;> decide +kernel
  exact with_seventeen (second_orders a b c p h) h (lift_reflection o z l)
    ((Nat.odd_iff.mpr (by decide : 693 % 2 = 1)).mul o.pow) d

end Fault.Lattice

/- If Frobenius only multiplies the roots by fixed odd-order factors, it fixes both roots. -/
namespace Fault.Lattice

open Arithmetic Finset

variable {K : Type} [Field K] {s : K →+* K} {x v y w : K}

theorem twist_line (a : s x = x * v) (b : s v = v) (d : v ≠ 0) :
    s (s (omegaPair x)) - omegaPair v * s (omegaPair x) + omegaPair x = 0 := by
  simp only [omegaPair, map_add, map_mul, map_inv₀, a, b, mul_inv]
  linear_combination -(x + x⁻¹) * (mul_inv_cancel₀ d)

theorem twist_equal (a : s x = x * v) (b : s v = v) (e : s y = y * w) (f : s w = w)
    (d : v ≠ 0) (g : w ≠ 0) (hp : (4 : K) ≠ 0)
    (z : omegaPair x + omegaPair y = 4) : s (omegaPair x) = omegaPair x ∨ v = 1 := by
  have h1 := twist_line a b d
  have h2 := twist_line e f g
  have h3 := congrArg s z
  rw [map_add, map_ofNat] at h3
  have h4 := congrArg s h3
  rw [map_add, map_ofNat] at h4
  have id : (omegaPair v - omegaPair w) * s (omegaPair y) = 4 * (omegaPair v - 2) := by
    linear_combination h1 + h2 - h4 + omegaPair v * h3 - z
  by_cases t : omegaPair v - omegaPair w = 0
  · rw [t, zero_mul] at id
    have m := sub_eq_zero.mp ((mul_eq_zero.mp id.symm).resolve_left hp)
    unfold omegaPair at m
    have h := congrArg (fun r => r * v) m
    simp only [add_mul, inv_mul_cancel₀ d] at h
    right
    apply sub_eq_zero.mp
    exact pow_eq_zero (n := 2) (by linear_combination h)
  left
  have j := congrArg s id
  have vfix : s (omegaPair v) = omegaPair v := by rw [omegaPair, map_add, map_inv₀, b]
  have wfix : s (omegaPair w) = omegaPair w := by rw [omegaPair, map_add, map_inv₀, f]
  rw [map_mul, map_sub, map_mul, map_sub, vfix, wfix, map_ofNat, map_ofNat] at j
  have t₁ := s.injective (mul_left_cancel₀ t (j.trans id.symm))
  exact by linear_combination h3 - z - t₁

theorem no_twist {l : ℕ} (ho : Odd l) (nv : v^l = 1) (nw : w^l = 1)
    (a : s x = x * v) (b : s v = v) (e : s y = y * w) (f : s w = w)
    (d : x ≠ 0) (hp : (4 : K) ≠ 0)
    (z : omegaPair x + omegaPair y = 4) : v = 1 := by
  rcases twist_equal a b e f (power_unit ho.pos nv) (power_unit ho.pos nw) hp z with t|t
  · have h : s (s (s (s x))) = x := trace_fix d (by rw [t, t])
    have id : s (s (s (s x))) = x * v^4 := by simp only [map_mul, a, b]; ring
    rw [id] at h
    have q : v^4 = 1 := mul_left_cancel₀ d (h.trans (mul_one _).symm)
    have g : l.Coprime 4 := (Nat.coprime_two_right.mpr ho).pow_right 2
    have r := pow_gcd_eq_one v nv q
    rwa [g.gcd_eq_one, pow_one] at r
  · exact t

end Fault.Lattice

/- Repeated prime factors. A nontrivial automorphism over the previous period cannot move an active
frequency. -/
namespace Fault.Lattice

open Arithmetic Finset

variable {K : Type} [Field K] {l p u f N : ℕ}

theorem peel_lift [CharP K p] [Fact p.Prime]
    (hp : (4 : K) ≠ 0) (hn : 0 < N) (hl : l.Prime) (ho : Odd l)
    (ld : l ∣ N) (w : N ∣ p^f - 1) (nw : ¬ N * l ∣ p^f - 1)
    {x y : K} (hx : x^(N * l) = 1) (hy : y^(N * l) = 1)
    (e : omegaPair x + omegaPair y = 4) : x^N = 1 := by
  obtain ⟨k, d⟩ := w
  have g : l.Coprime k := hl.coprime_iff_not_dvd.mpr (fun h =>
    nw (by rw [d]; exact mul_dvd_mul (dvd_refl _) h))
  have q : p^f = N * k + 1 := by have := Nat.one_le_pow f p (Fact.out : p.Prime).pos; omega
  let s := iterateFrobenius K p f
  have id (a : K) : s a = a * (a^N)^k := by
    change a^(p^f) = _
    rw [q, pow_succ', pow_mul]
  have fixed (a : K) (ha : a^(N * l) = 1) :
      ((a^N)^k)^l = 1 ∧ s ((a^N)^k) = (a^N)^k := by
    have eq : ((a^N)^k)^l = 1 := by
      rw [pow_mul] at ha
      rw [← pow_mul, mul_comm k l, pow_mul, ha, one_pow]
    exact ⟨eq, by rw [id, one_if_multiple eq ld, one_pow, mul_one]⟩
  obtain ⟨a, b⟩ := fixed x hx
  obtain ⟨c, d⟩ := fixed y hy
  have t := no_twist ho a c (id _) b (id _) d (power_unit (mul_pos hn hl.pos) hx) hp e
  rw [pow_mul] at hx
  have z := pow_gcd_eq_one _ hx t
  rwa [g.gcd_eq_one, pow_one] at z

theorem Gate.lift (g : Gate N p u) (hl : l.Prime)
    (ld : l ∣ u) (w : (2 * N) * u ∣ p^f - 1) (nw : ¬(2 * N) * u * l ∣ p^f - 1) :
    Gate N p (u * l) := by
  have ho : Odd l := Nat.not_even_iff_odd.mp
    (fun v => g.odd.not_two_dvd_nat (dvd_trans (even_iff_two_dvd.mp v) ld))
  refine ⟨g.prime, g.large, g.factor, g.split, g.odd.mul ho, fun d => ?_, ?_⟩
  · exact (g.prime.dvd_mul.mp d).elim g.not_div (fun a => g.not_div (dvd_trans a ld))
  intro L _ _ x y hx hy h e
  letI : Fact p.Prime := ⟨g.prime⟩
  have p2 : (2 : L) ≠ 0 := by
    have q : ¬ p ∣ 2 := Nat.not_dvd_of_pos_of_lt (by decide) (by have := g.large; omega)
    exact_mod_cast (show ((2 : ℕ) : L) ≠ 0 from mt (CharP.cast_eq_zero_iff L p 2).mp q)
  have p4 : (4 : L) ≠ 0 := by rw [show (4 : L) = 2 * 2 by ring]; exact mul_ne_zero p2 p2
  have op : 0 < (2 * N) * u := by have := g.pos; have k := g.room; positivity
  rw [show 2 * (N * (u * l)) = (2 * N) * u * l by ring] at hx hy
  have lu := dvd_mul_of_dvd_right ld (2 * N)
  have ax := peel_lift p4 op hl ho lu w nw hx hy e
  have ay := peel_lift p4 op hl ho lu w nw hy hx ((add_comm _ _).trans e)
  exact g.confined _ _ (by rwa [show 2 * (N * u) = (2 * N) * u by ring])
    (by rwa [show 2 * (N * u) = (2 * N) * u by ring])
    (h.imp (propagate_minus p2 ax) (propagate_minus p2 ay)) e

end Fault.Lattice

/- A single test modulo the square of a new prime certifies arbitrarily high powers. -/
namespace Fault.Lattice

open Arithmetic Finset

variable {N l p u f B : ℕ}

structure Raise (N p u l f : ℕ) : Prop where
  prime : l.Prime
  coprime : ((2 * N) * u).Coprime l
  divides : (2 * N) * u * l ∣ p^f - 1
  once : ¬l^2 ∣ p^f - 1

theorem Raise.step (r : Raise N p u l f) (hp : p.Prime) (k : ℕ) :
    (2 * N) * (u * l^(k + 1)) ∣ p^(f * l^k) - 1 ∧ ¬(2 * N) * (u * l^(k + 1)) * l ∣ p^(f * l^k) - 1 := by
  letI : Fact l.Prime := ⟨r.prime⟩
  have two := Nat.Coprime.of_dvd_left
    (dvd_mul_of_dvd_left (dvd_mul_right 2 N) u) r.coprime
  have odd : Odd l := Nat.coprime_two_right.mp two.symm
  have e : 1 < p^f := by
    have b := r.once
    have t := Nat.one_le_pow f p hp.pos
    exact lt_of_le_of_ne t (by intro h; rw [← h] at b; exact b (by simp))
  have h : l ∣ p^f - 1 := dvd_trans (dvd_mul_left _ _) r.divides
  have n : ¬l ∣ p^f := by
    intro d
    have u1 := (Nat.dvd_sub_iff_right e.le d).mp h
    exact r.prime.not_dvd_one u1
  have t : padicValNat l (p^f - 1) = 1 := by
    have v (n : ℕ) := padicValNat_dvd_iff_le (n := n) (p := l) (a := p^f - 1) (by omega)
    have w := (v (n := 1)).mp (by simpa using h)
    have q := mt (v (n := 2)).mpr r.once
    omega
  have v := padicValNat.pow_sub_pow odd e h n (pow_ne_zero k r.prime.ne_zero)
  rw [one_pow, t, padicValNat.prime_pow, ← pow_mul] at v
  have h1 : 1 < p^(f * l^k) := by rw [pow_mul]; exact Nat.one_lt_pow (pow_ne_zero _ r.prime.ne_zero) e
  have val (i : ℕ) : l^i ∣ p^(f * l^k) - 1 ↔ i ≤ 1 + k := by
    rw [padicValNat_dvd_iff_le (by omega), v]
  constructor
  · rw [← mul_assoc]
    apply (r.coprime.pow_right (k + 1)).mul_dvd_of_dvd_of_dvd _ ((val _).mpr (by omega))
    have z : 1 ≡ p^f [MOD (2 * N) * u] :=
      (Nat.modEq_iff_dvd' e.le).mpr (dvd_trans (dvd_mul_right _ _) r.divides)
    apply (Nat.modEq_iff_dvd' h1.le).mp
    simpa only [one_pow, ← pow_mul] using z.pow (l^k)
  · intro z
    have u : l^(k + 1 + 1) ∣ p^(f * l^k) - 1 := by
      rw [pow_succ]
      exact dvd_trans (mul_dvd_mul (dvd_mul_of_dvd_right (dvd_mul_left _ _) _) (dvd_refl _)) z
    exact (show ¬ k + 1 + 1 ≤ 1 + k by omega) ((val _).mp u)

theorem Gate.powers (g : Gate N p (u * l)) (h : Raise N p u l f) (k : ℕ) :
    Gate N p (u * l^(k + 1)) := by
  induction k with
  | zero => simpa using g
  | succ k ih =>
    have a := h.step g.prime k
    rw [pow_succ l (k + 1), ← mul_assoc]
    exact ih.lift h.prime (dvd_mul_of_dvd_right (by rw [pow_succ]; exact dvd_mul_left _ _) _)
      a.1 a.2

end Fault.Lattice
