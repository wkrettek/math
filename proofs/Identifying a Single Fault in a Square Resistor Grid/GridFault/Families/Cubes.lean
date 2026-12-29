import GridFault.Families.Divisors

/-!
# A fourth independent exponent and an infinite sequence of primes
-/

noncomputable section

/- Characteristic 19457. Compare the sum and squared difference of each trace with its Frobenius conjugate. -/
namespace Fault.Lattice.Nine
open Arithmetic

def roots : List ℤ := [2, 9248, 11987, 17679, 19456]
def value (i : ℕ) : ℤ := ((4541 : ℤ)^i + 4541^(256 - i)) % 19457
def members : List ℤ := (List.range 256).map value

def condition (a c d : ℤ) :=
  (a * a - 4) * (c * c - 4) * d * d - ((8 - a * c)^2 - 4 * d * d) * (d * d - 4)

def test (a c d : ℤ) :=
  if (19457 : ℤ) ∣ condition a c d then
    members.all (fun b => decide (¬(19457 : ℤ) ∣ a * c + b * d - 8)) else true

set_option maxRecDepth 20000
set_option maxHeartbeats 20000000

theorem table : (members.all (fun a => roots.tail.all fun c => roots.all (test a c))) = true :=
  by decide +kernel

theorem impossible {a b c d : ℤ} (ha : a∈members) (hb : b∈members)
    (hc : c∈roots.tail) (hd : d∈roots) (g : (19457 : ℤ) ∣ condition a c d)
    (e : (19457 : ℤ) ∣ a * c + b * d - 8) : False := by
  have v := table
  simp only [List.all_eq_true] at v
  have r := v _ ha _ hc _ hd
  rw [test, if_pos g, List.all_eq_true] at r
  exact of_decide_eq_true (r _ hb) e

variable {K : Type} [Field K] [CharP K 19457]

theorem power (k : ℕ) : (4541 : K)^k = 1 ↔ (19457 : ℤ) ∣ (4541 : ℤ)^k - 1 := by
  have e := CharP.intCast_eq_zero_iff K 19457 ((4541 : ℤ)^k - 1)
  push_cast at e
  simpa only [sub_eq_zero] using e

theorem base (K : Type) [Field K] [CharP K 19457] : IsPrimitiveRoot (4541 : K) 256 := by
  apply IsPrimitiveRoot.mk_of_lt _ (by decide)
  · rw [power]
    decide +kernel
  have r : ∀ k : ℕ, k < 256 → 0 < k → ¬(19457 : ℤ) ∣ (4541 : ℤ)^k - 1 := by decide +kernel
  exact fun k h t e => r _ t h ((power _).mp e)

theorem member {x : K} (hx : x^256 = 1) : ∃ a∈members, omegaPair x = (a : K) := by
  obtain ⟨i, v, rfl⟩ := (base K).eq_pow_of_pow_eq_one hx
  have u : ((4541 : K)^i)⁻¹ = (4541 : K)^(256 - i) := by
    apply inv_eq_of_mul_eq_one_right
    rw [← pow_add, Nat.add_sub_of_le v.le, (base K).pow_eq_one]
  refine ⟨value i, List.mem_map.mpr ⟨i, List.mem_range.mpr v, rfl⟩, ?_⟩
  unfold value omegaPair
  rw [u, Int.emod_def]
  push_cast
  have z : (19457 : K) = 0 := by simpa using CharP.cast_eq_zero K 19457
  rw [z, zero_mul, sub_zero]

end Fault.Lattice.Nine

/- The small conductor 9 is exceptional for simple order arguments. The two
rational equations exclude every nonconstant ninth-root component. -/
namespace Fault.Lattice.Nine
open Arithmetic

variable {K : Type} [Field K] [CharP K 19457] {x y : K}

theorem other (h : x^9 = 1) (n : x ≠ 1) : ∃ c∈roots.tail, omegaPair x = (c : K) := by
  have z : (19457 : K) = 0 := by simpa using CharP.cast_eq_zero K 19457
  rcases mul_eq_zero.mp (cubic h n) with k|k
  · refine ⟨19456, by decide, ?_⟩
    push_cast
    linear_combination k - z
  have r : (omegaPair x - 9248) * (omegaPair x - 11987) * (omegaPair x - 17679) = 0 := by
    linear_combination k + (-2 * omegaPair x^2 + 24992 * omegaPair x - 100725665) * z
  simp only [mul_eq_zero, sub_eq_zero] at r
  rcases r with (r|r)|r
  · exact ⟨9248, by decide, by push_cast; exact r⟩
  · exact ⟨11987, by decide, by push_cast; exact r⟩
  exact ⟨17679, by decide, by push_cast; exact r⟩

theorem down (hx : x^(256 * 9) = 1) (hy : y^(256 * 9) = 1) (e : omegaPair x + omegaPair y = 4) :
    x^256 = 1 := by
  obtain ⟨a, X, ha, hX, rfl⟩ := halves (by decide : Nat.Coprime 256 9) (power_unit (by decide) hx) hx
  obtain ⟨b, Y, hb, hY, rfl⟩ := halves (by decide : Nat.Coprime 256 9) (power_unit (by decide) hy) hy
  by_cases h : X = 1
  · rwa [h, mul_one]
  obtain ⟨i, li, p⟩ := member ha
  obtain ⟨j, lj, q⟩ := member hb
  obtain ⟨c, lc, r⟩ := other hX h
  obtain ⟨d, ld, s⟩ : ∃ d∈roots, omegaPair Y = (d : K) := by
    by_cases t : Y = 1
    · exact ⟨2, by decide, by simp [omegaPair, t]; ring⟩
    obtain ⟨d, hd, w⟩ := other hY t
    exact ⟨d, List.mem_of_mem_tail hd, w⟩
  have u := twin ha hb hX hY e (conjugate ha hb hX hY e)
  rw [p, q, r, s] at u
  obtain ⟨A, B⟩ := u
  have z : ∀ n : ℤ, (n : K) = 0 → (19457 : ℤ) ∣ n :=
    fun n => (CharP.intCast_eq_zero_iff K 19457 n).mp
  exfalso
  apply impossible li lj lc ld
  · apply z
    unfold condition
    push_cast
    linear_combination (d : K)^2 * B + ((j : K) * d + 8 - i * c) * ((d : K)^2 - 4) * A
  apply z
  push_cast
  linear_combination A

theorem gate : Gate 128 19457 9 := by
  refine ⟨Prime19457.prime, by decide, by decide, by decide, by decide, by decide, ?_⟩
  intro K _ _ x y h k _ e
  exact ⟨down h k e, down k h ((add_comm _ _).trans e)⟩

end Fault.Lattice.Nine

/- The exact second power of 3 in 19457 squared minus one controls every subsequent lift. -/
namespace Fault.Lattice.Nine
open Arithmetic

theorem rise (k : ℕ) :
    256 * 3^(2 + k) ∣ 19457^(2 * 3^k) - 1 ∧ ¬256 * 3^(2 + k) * 3 ∣ 19457^(2 * 3^k) - 1 := by
  letI : Fact (Nat.Prime 3) := ⟨by decide⟩
  have t : padicValNat 3 (19457^2 - 1) = 2 := by
    have v (n : ℕ) := padicValNat_dvd_iff_le (n := n) (p := 3) (a := 19457^2 - 1) (by decide)
    have l := (v 2).mp (by decide)
    have h := mt (v 3).mpr (by decide)
    omega
  have v := padicValNat.pow_sub_pow (by decide : Odd 3) (by decide : 1 < 19457^2)
    (by decide) (by decide) (pow_ne_zero k (by decide : (3 : ℕ) ≠ 0))
  rw [one_pow, t, padicValNat.prime_pow, ← pow_mul] at v
  have h : 1 < (19457 : ℕ)^(2 * 3^k) := Nat.one_lt_pow (by positivity) (by decide)
  have u (j : ℕ) : 3^j ∣ 19457^(2 * 3^k) - 1 ↔ j ≤ 2 + k := by
    rw [padicValNat_dvd_iff_le (by omega), v]
  constructor
  · exact ((by decide : Nat.Coprime 256 3).pow_right _).mul_dvd_of_dvd_of_dvd
      (power_period (by decide) (by decide) _) ((u _).mpr le_rfl)
  intro x
  have a : 3^(2 + k + 1) ∣ 19457^(2 * 3^k) - 1 := by
    rw [pow_succ]; exact (mul_dvd_mul (dvd_mul_left ..) (dvd_refl _)).trans x
  exact (Nat.not_succ_le_self _) ((u _).mp a)

theorem all (k : ℕ) : Gate 128 19457 (3^k) := by
  have a (i : ℕ) : Gate 128 19457 (3^(2 + i)) := by
    induction i with
    | zero => exact gate
    | succ i ih =>
      rw [← Nat.add_assoc, pow_succ]
      exact ih.lift (by decide) (dvd_pow_self 3 (by omega)) (rise i).1 (rise i).2
  rcases k with _|_|k
  · exact (Prime19457.Compatible.one ..).orders Prime19457.prime (by decide) (by decide) (by decide) |>.gate
  · refine ⟨Prime19457.prime, by decide, by decide, by decide, by decide, by decide, ?_⟩
    intro K _ _ x y hx hy _ e
    have f := one_if_multiple hx (by decide : 2 * (128 * (3^1)) ∣ 256 * 9)
    have g := one_if_multiple hy (by decide : 2 * (128 * (3^1)) ∣ 256 * 9)
    exact ⟨down f g e, down g f ((add_comm _ _).trans e)⟩
  rw [show k + 1 + 1 = 2 + k by omega]
  exact a k

end Fault.Lattice.Nine

/- An explicit independent set of odd multipliers, with no bound on any exponent. -/
namespace Fault.Lattice.Nine
open Arithmetic

variable {m q e u : ℕ}

def Eligible (q : ℕ) := q.Prime ∧ 3 < q ∧ ¬q ∣ (19457^2)^2 - 1 ∧
    ∃ e, e.Coprime 6 ∧ q ∣ (19457^2)^e + 1

theorem compatible (a : ℕ) (h : Eligible q) :
    Prime19457.Compatible (128 * 3^a) (19457^(2 * 3^a)) q := by
  obtain ⟨hp, w, t, e, he, x⟩ := h
  have y : e.Coprime 2 ∧ e.Coprime 3 := Nat.coprime_mul_iff_right.mp he
  have s : q.Coprime (2 * (128 * 3^a)) := by
    rw [← mul_assoc, show 2 * 128 = 2^8 by decide, Nat.coprime_mul_iff_right]
    exact ⟨(hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by decide : 0 < 2) (by omega : 2 < q))).pow_right _,
      (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by decide) w)).pow_right _⟩
  rw [pow_mul]
  refine ⟨hp.odd_of_ne_two (by omega), s, Scale.test_short hp (by decide) t
    (Nat.coprime_mul_iff_right.mpr ⟨y.1, y.2.pow_right _⟩) x, e, Nat.coprime_two_right.mp y.1, ?_⟩
  rw [← pow_mul, mul_comm]
  exact Prime19457.extend x (by decide : Odd 3).pow

theorem assemble (a : ℕ) (x : Prime19457.Compatible (128 * 3^a) (19457^(2 * 3^a)) u) :
    Gate 128 19457 (3^a * u) := by
  apply Scale.adjoin (all a) (by positivity : 0 < 2 * 3^a) _ x
  rw [← mul_assoc]
  exact ((by decide : Nat.Coprime (2 * 128) 3).pow_right _).mul_dvd_of_dvd_of_dvd
    (power_period (by decide) (by decide) _) (Scale.period (by decide) (by decide) _)

theorem four (a b c d : ℕ) : Gate 128 19457 (3^a * (29^b * 229^c * 281^d)) := by
  have r : Nine.Eligible 29 := ⟨by decide, by decide, by decide, 7, by decide, by decide⟩
  have s : Nine.Eligible 229 := ⟨by decide +kernel, by decide, by decide, 19, by decide, by decide⟩
  have t : Nine.Eligible 281 := ⟨by decide +kernel, by decide, by decide, 5, by decide, by decide⟩
  exact Nine.assemble a ((((Nine.compatible a r).power b).mul
    ((Nine.compatible a s).power c)).mul ((Nine.compatible a t).power d))

end Fault.Lattice.Nine

namespace Fault.Grid
open Lattice

theorem grid128_four {m : ℕ} (a b c d : ℕ) (n : m + 2 = 128 * (3^a * (29^b * 229^c * 281^d))) :
    Claim m :=
  grid128_gate n (Nine.four a b c d)
/- Choose an infinite increasing sequence first. All exponents and even the
   length of the product can then be specified independently. -/

namespace Sequence128

abbrev Stage := {w : ℕ // Odd w ∧ ¬19457 ∣ w}

theorem pick (B : ℕ) (s : Stage) :
    ∃ q : ℕ, B + 19457 < q ∧ s.val < q ∧ q.Prime ∧ ∀ u k, u ∣ s.val^k → Gate 128 19457 u →
      ∀ j, Gate 128 19457 (u * q^j) := by
  obtain ⟨q, a, b, c, h⟩ := grid128_pool (p := 19457) (.inr rfl) s.property.1 s.property.2 (B + 19457)
  exact ⟨q, a, b, c, fun u k d g j => (h u k d g j).1⟩

def fresh (B : ℕ) (s : Stage) := (pick B s).choose

def nextStage (B : ℕ) (s : Stage) : Stage := by
  have hp : (fresh B s).Prime := (pick B s).choose_spec.2.2.1
  have ha : B + 19457 < fresh B s := (pick B s).choose_spec.1
  refine ⟨s.val * fresh B s, s.property.1.mul (hp.odd_of_ne_two (by omega)), ?_⟩
  rw [Prime19457.prime.dvd_mul, Nat.dvd_prime hp]
  exact fun e => (e.resolve_left s.property.2).elim (by decide) (by omega)

def pool (B : ℕ) : ℕ → Stage
  | 0 => ⟨3 * 29 * 229 * 281, Nat.odd_iff.mpr (by decide), by decide⟩
  | n + 1 => nextStage B (pool B n)

def P (B i : ℕ) := fresh B (pool B i)

theorem increasing (B : ℕ) : StrictMono (P B) := by
  apply strictMono_nat_of_lt_succ
  intro i
  have l : P B i ≤ (pool B (i + 1)).val :=
    Nat.le_mul_of_pos_left (P B i) (pool B i).property.1.pos
  exact lt_of_le_of_lt l (pick B (pool B (i + 1))).choose_spec.2.1

theorem segment (B : ℕ) (e : ℕ → ℕ) {u k : ℕ} (h : u ∣ (pool B 0).val^k)
    (g : Gate 128 19457 u) (r : ℕ) :
    let v := u * ∏ i ∈ Finset.range r, P B i ^ e i
    (∃ j, v ∣ (pool B r).val^j) ∧ Gate 128 19457 v := by
  induction r with
  | zero => simpa using And.intro (show ∃ j, u ∣ (pool B 0).val^j from ⟨k, h⟩) g
  | succ r ih =>
    dsimp only at ih ⊢
    obtain ⟨⟨j, d⟩, a⟩ := ih
    rw [Finset.prod_range_succ, ← mul_assoc]
    refine ⟨⟨j + e r, ?_⟩, (pick B (pool B r)).choose_spec.2.2.2 _ _ d a _⟩
    change _ ∣ ((pool B r).val * P B r)^(j + e r)
    rw [mul_pow]
    exact Nat.mul_dvd_mul (d.trans (Nat.pow_dvd_pow _ (by omega)))
      (Nat.pow_dvd_pow _ (by omega))

end Sequence128
open Sequence128

/-- One sequence, independent of the length, the four initial exponents and
    every new exponent. All fixed triple claims use the physical meter model. -/
theorem grid128_infinite (B : ℕ) :
    ∃ q : ℕ → ℕ, StrictMono q ∧ (∀ i, B < q i ∧ (q i).Prime) ∧
      ∀ (a b c d r : ℕ) (e : ℕ → ℕ) (m : ℕ),
        m + 2 = 128 * (3^a * (29^b * 229^c * 281^d) * (∏ i ∈ Finset.range r, q i ^ e i)) → Claim m := by
  refine ⟨P B, increasing B, fun i => ?_, ?_⟩
  · have h := (pick B (pool B i)).choose_spec
    exact ⟨lt_trans (Nat.lt_add_of_pos_right (by decide : 0 < 19457)) h.1, h.2.2.1⟩
  intro a b c d r e m n
  have h : 3^a * (29^b * 229^c * 281^d) ∣ (pool B 0).val^(a + (b + c + d)) := by
    change _ ∣ (3 * 29 * 229 * 281 : ℕ)^(a + (b + c + d))
    rw [pow_add, pow_add _ (b + c), pow_add _ b]
    exact mul_dvd_mul (pow_dvd_pow_of_dvd (by decide) _)
      (mul_dvd_mul (mul_dvd_mul (pow_dvd_pow_of_dvd (by decide) _)
        (pow_dvd_pow_of_dvd (by decide) _)) (pow_dvd_pow_of_dvd (by decide) _))
  exact grid128_gate n (Sequence128.segment B e h (Nine.four a b c d) r).2

end Fault.Grid
