import GridFault.Arithmetic.Orders
import GridFault.Families.Trace

/-!
# Adjoining prime powers at the 128-square

An odd Frobenius exponent inverts the initial multiplier. For each new
prime use a power fixing the old roots and inverting the new ones.
`remove` uses the polynomial certificate. The remaining powers then follow
from the general lifting lemma.
-/

namespace Fault.Lattice.Uniform

set_option maxHeartbeats 2000000

variable {l r u : ℕ} {K : Type} [Field K] {a b z X Y A B c d : K}

/-- Eliminating B from the trace equation gives two linear factors in A. -/
theorem factor [CharP K 119297] (x : A * c + B * d = 8)
    (y : (A^2 - 4) * (c^2 - 4) = (B^2 - 4) * (d^2 - 4)) :
    ∃ s : Bool, A * pm s c d = rn s c d := by
  have h4 : (4 : K) ≠ 0 := by exact_mod_cast (show ((4 : ℕ) : K) ≠ 0 from
    mt (CharP.cast_eq_zero_iff K 119297 4).mp (by decide))
  have t : 4 * ((A * (c - d) - (8 - c * d - d * d)) * (A * (c + d) - (8 + c * d - d * d))) = 0 := by
    linear_combination d^2 * y - (d^2 - 4) * (A * c - B * d - 8) * x
  rcases mul_eq_zero.mp ((mul_eq_zero.mp t).resolve_left h4) with f|f
  · exact ⟨false, sub_eq_zero.mp f⟩
  exact ⟨true, sub_eq_zero.mp f⟩

theorem short (p : l.Prime) (hx : X^l = 1) (n : X ≠ 1) (hy : Y^l = 1) :
    ∃ k, k ≤ l / 2 ∧ omegaPair Y = omegaPair (X^k) := by
  have prim : IsPrimitiveRoot X l := by
    apply IsPrimitiveRoot.mk_of_lt _ p.pos
    · exact hx
    intro i a b g
    have c : Nat.Coprime l i := p.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt a b)
    have e := pow_gcd_eq_one X hx g
    rw [c.gcd_eq_one, pow_one] at e
    exact n e
  letI : NeZero l := ⟨p.ne_zero⟩
  obtain ⟨k, klt, rfl⟩ := prim.eq_pow_of_pow_eq_one hy
  by_cases f : k ≤ l / 2
  · exact ⟨k, f, rfl⟩
  have t : X^(l - k) = (X^k)⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    rw [← pow_add, Nat.sub_add_cancel klt.le, hx]
  refine ⟨l - k, by omega, ?_⟩
  rw [t, omegaPair, omegaPair, inv_inv, add_comm]

theorem twins (ha : a ≠ 0) (hb : b ≠ 0) (nx : X ≠ 0) (ny : Y ≠ 0)
    (e : omegaPair (a * X) + omegaPair (b * Y) = 4)
    (f : omegaPair (a * X⁻¹) + omegaPair (b * Y⁻¹) = 4) :
    omegaPair b * omegaPair Y + omegaPair a * omegaPair X = 8 ∧
    (omegaPair b^2 - 4) * (omegaPair Y^2 - 4) = (omegaPair a^2 - 4) * (omegaPair X^2 - 4) := by
  constructor
  · unfold omegaPair at e f ⊢
    simp only [mul_inv, inv_inv] at e f
    linear_combination e + f
  rw [← Nine.product ha nx, ← Nine.product hb ny]
  rw [show omegaPair (a * X) - omegaPair (a * X⁻¹) = -(omegaPair (b * Y) - omegaPair (b * Y⁻¹))
    by linear_combination e - f, neg_sq]

variable [CharP K 119297] [Fact (Nat.Prime 119297)]

theorem invert (h : z^l = 1) (p : 0 < l) (t : l ∣ 119297^r + 1) :
    iterateFrobenius K 119297 r z = z⁻¹ := by
  apply mul_right_cancel₀ (power_unit p h)
  change z^(119297^r) * z = _
  rw [← pow_succ, one_if_multiple h t, inv_mul_cancel₀ (power_unit p h)]

theorem fixed (h : z^l = 1) (L : l = 3 ∨ l = 5 ∨ l = 17) :
    iterateFrobenius K 119297 4 (omegaPair z) = omegaPair z := by
  have m : l ∣ 119297^4 - 1 ∨ l ∣ 119297^4 + 1 := by rcases L with rfl|rfl|rfl <;> decide
  rw [omegaPair, map_add, map_inv₀]
  rcases m with t|t
  · have a : iterateFrobenius K 119297 4 z = z := Cross.pin (one_if_multiple h t)
    rw [a]
  rw [invert h (by omega) t, inv_inv, add_comm]

/-- If a trace is fixed by the fourth Frobenius power then its root is fixed by the eighth. -/
theorem small (ha : a^(256 * u) = 1) (n : 0 < u)
    (cut : Nat.gcd (256 * u) (119297^8 - 1) ∣ 3840)
    (v : iterateFrobenius K 119297 4 (omegaPair a) = omegaPair a) :
    a^3840 = 1 := by
  have nz := power_unit (by positivity) ha
  let σ := iterateFrobenius K 119297 4
  have t : σ (σ a) = a := by
    apply quadratic_fix (a := 1) (b := -omegaPair a) (c := 1)
      (map_one σ) ((map_neg σ _).trans (congrArg Neg.neg v)) (map_one σ) (.inl one_ne_zero)
    unfold omegaPair
    field_simp
    ring
  have w : iterateFrobenius K 119297 8 a = a := by
    change a^(119297^(4 + 4)) = a
    rw [pow_add, pow_mul]
    exact t
  exact one_if_multiple (pow_gcd_eq_one a ha (Cross.period_dvd nz w)) cut

theorem remove (L : l = 3 ∨ l = 5 ∨ l = 17) (n : 0 < u)
    (pin : 256 * u ∣ 119297^r - 1) (inv : l ∣ 119297^r + 1)
    (cut : Nat.gcd (256 * u) (119297^8 - 1) ∣ 3840)
    (ha : a^(256 * u) = 1) (hb : b^(256 * u) = 1) (hx : X^l = 1) (hy : Y^l = 1)
    (e : omegaPair (a * X) + omegaPair (b * Y) = 4) : X = 1 := by
  by_contra ne
  have p : l.Prime := by rcases L with rfl|rfl|rfl <;> decide
  let φ := iterateFrobenius K 119297 r
  have pa : φ a = a := Cross.pin (one_if_multiple ha pin)
  have pb : φ b = b := Cross.pin (one_if_multiple hb pin)
  have f : omegaPair (a * X⁻¹) + omegaPair (b * Y⁻¹) = 4 := by
    simpa only [omegaPair, map_add, map_mul, map_inv₀, map_ofNat, pa, pb,
      show φ X = X⁻¹ from invert hx p.pos inv, show φ Y = Y⁻¹ from invert hy p.pos inv]
      using congrArg φ e
  obtain ⟨x, y⟩ := twins (power_unit (by positivity) ha) (power_unit (by positivity) hb)
    (power_unit p.pos hx) (power_unit p.pos hy) e f
  obtain ⟨s, t⟩ := factor x y
  obtain ⟨k, h, j⟩ := short p hx ne hy
  obtain ⟨w, hw⟩ := certified s L h
  apply sound hx ne hw
  by_cases z : pm s (omegaPair Y) (omegaPair X) = 0
  · apply zero hx p.pos (a := 1) (one_pow _) s k
    rw [← j, ← t, z, mul_zero, mul_zero]
  have b0 : b^3840 = 1 := by
    apply small hb n cut
    apply mul_right_cancel₀ z
    have v := congrArg (iterateFrobenius K 119297 4) t
    cases s <;> simp only [pm, rn, Bool.false_eq_true, ↓reduceIte, map_mul, map_sub, map_ofNat,
      map_add, fixed hx L, fixed hy L] at v t ⊢ <;> exact v.trans t.symm
  apply zero hx p.pos b0 s k
  rw [← j]
  exact t

end Fault.Lattice.Uniform

namespace Fault.Lattice.Uniform

variable {l r u v : ℕ}

theorem adjoin (L : l = 3 ∨ l = 5 ∨ l = 17) (g : Gate 128 119297 u)
    (pin : 256 * u ∣ 119297^r - 1) (inv : l ∣ 119297^r + 1)
    (cut : Nat.gcd (256 * u) (119297^8 - 1) ∣ 3840) :
    Gate 128 119297 (u * l) := by
  have c : (256 * u).Coprime l := by
    have p : l.Prime := by rcases L with rfl|rfl|rfl <;> decide
    apply Nat.Coprime.symm
    apply p.coprime_iff_not_dvd.mpr
    intro h
    have z := h.trans pin
    have n : 0 < 119297^r := by positivity
    rcases L with rfl|rfl|rfl <;> omega
  refine ⟨g.prime, g.large, g.factor, g.split,
    g.odd.mul (by rcases L with rfl|rfl|rfl <;> decide), fun h => ?_, ?_⟩
  · exact (g.prime.dvd_mul.mp h).elim g.not_div
      (show ¬119297 ∣ l by rcases L with rfl|rfl|rfl <;> decide)
  intro K _ _ x y hx hy w e
  letI : Fact (Nat.Prime 119297) := ⟨g.prime⟩
  have h2 : (2 : K) ≠ 0 := by exact_mod_cast (show ((2 : ℕ) : K) ≠ 0 from
    mt (CharP.cast_eq_zero_iff K 119297 2).mp (by decide))
  have q : 0 < 256 * u * l := Nat.mul_pos (Nat.mul_pos (by decide) g.pos) (by omega)
  rw [show 2 * (128 * (u * l)) = 256 * u * l by ring] at hx hy
  obtain ⟨a, X, ha, hX, rfl⟩ := halves c (power_unit q hx) hx
  obtain ⟨b, Y, hb, hY, rfl⟩ := halves c (power_unit q hy) hy
  have tx := remove L g.pos pin inv cut ha hb hX hY e
  have ty := remove L g.pos pin inv cut hb ha hY hX ((add_comm _ _).trans e)
  rw [tx, ty, mul_one, mul_one] at w e ⊢
  exact g.confined _ _ (by rwa [← mul_assoc]) (by rwa [← mul_assoc])
    (w.imp (propagate_minus h2 ha) (propagate_minus h2 hb)) e

/-- Only the part of the multiplier dividing p^4 - 1 can survive. -/
theorem cutoff (small : 256 * v ∣ 1280 * u)
    (clear : u.Coprime ((119297^4 - 1) / 3))
    (old : 256 * v ∣ 119297^r - 1) (shortOrder : Nat.gcd r 8 ∣ 4) :
    Nat.gcd (256 * v) (119297^8 - 1) ∣ 3840 := by
  let k := Nat.gcd (256 * v) (119297^8 - 1)
  have a : k ∣ 1280 * u := (Nat.gcd_dvd_left _ _).trans small
  have b : k ∣ 119297^4 - 1 := by
    have t : k ∣ Nat.gcd (119297^r - 1) (119297^8 - 1) :=
      Nat.dvd_gcd ((Nat.gcd_dvd_left _ _).trans old) (Nat.gcd_dvd_right _ _)
    rw [Nat.pow_sub_one_gcd_pow_sub_one] at t
    obtain ⟨s, e⟩ := shortOrder
    rw [show (119297 : ℕ)^4 = (119297^(Nat.gcd r 8))^s by rw [← pow_mul, ← e]]
    exact power_period (by positivity) t _
  have c : k.gcd u ∣ 3 := by
    apply (Nat.Coprime.of_dvd_left (Nat.gcd_dvd_right _ _) clear).dvd_of_dvd_mul_left
    rw [show (119297^4 - 1) / 3 * 3 = (119297^4 - 1 : ℕ) by decide]
    exact (Nat.gcd_dvd_left _ _).trans b
  exact (Nat.dvd_gcd_mul_gcd_iff_dvd_mul.mpr a).trans
    (Nat.mul_dvd_mul (Nat.gcd_dvd_right _ _) c)

/-- Passing to an odd divisor preserves both the signs and confinement. -/
theorem restrict (g : Gate 128 119297 v) (e : u ∣ v) : Gate 128 119297 u := by
  refine ⟨g.prime, g.large, g.factor, g.split, g.odd.of_dvd_nat e,
    fun d => g.not_div (d.trans e), ?_⟩
  intro K _ _ x y hx hy w f
  obtain ⟨k, rfl⟩ := e
  have o := g.odd.of_dvd_nat (dvd_mul_left k u)
  have t {a : K} (h : a^(128 * u) = -1) : a^(128 * (u * k)) = -1 := by
    rw [← mul_assoc, pow_mul, h, o.neg_one_pow]
  have b : 2 * (128 * u) ∣ 2 * (128 * (u * k)) :=
    ⟨k, by ring⟩
  exact g.confined _ _ (one_if_multiple hx b) (one_if_multiple hy b) (w.imp t t) f

variable {d : ℕ}

theorem cubic (p : Nat.Prime 119297) : Gate 128 119297 3 := by
  have base : Gate 128 119297 1 := by
    refine ⟨p, by decide, by decide, by decide, by decide, by decide, ?_⟩
    intro K _ _ x y hx hy _ _
    exact ⟨hx, hy⟩
  have l : 3 = 3 ∨ 3 = 5 ∨ 3 = 17 := .inl rfl
  exact adjoin (r := 1) (l := 3) l base
    (by decide) (by decide) (by decide)

private theorem square {q a b : ℕ} (pos : 0 < q) (e : a ∣ q - 1) (f : b ∣ q + 1) :
    a * b ∣ q^2 - 1 := by
  have id : q^2 - 1 = (q - 1) * (q + 1) := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
    rw [Nat.succ_eq_add_one, Nat.add_sub_cancel, show (k + 1)^2 = k * (k + 1 + 1) + 1 by ring,
      Nat.add_sub_cancel]
  rw [id]
  exact mul_dvd_mul e f

theorem both (g : Gate 128 119297 u) (t : u ∣ 119297^d + 1) (o : Odd d)
    (clear : u.Coprime ((119297^4 - 1) / 3)) :
    Gate 128 119297 (u * 5 * 17) ∧ 256 * (u * 5 * 17) ∣ 119297^(8 * d) - 1 := by
  have r : 256 ∣ 119297^d - 1 := power_period g.prime.pos g.split _
  have p : 256 * u ∣ 119297^(2 * d) - 1 := by
    rw [mul_comm 2 d, pow_mul]; exact square (by positivity) r t
  have f : 5 ∣ 119297^(2 * d) + 1 :=
    Prime19457.extend (by decide : 5 ∣ 119297^2 + 1) o
  have k : Nat.gcd (2 * d) 8 ∣ 4 := by
    rw [show 8 = 2 * 4 by rfl, Nat.gcd_mul_left,
      ((Nat.coprime_two_right.mpr o).pow_right 2).gcd_eq_one]
    decide
  have h : 5 = 3 ∨ 5 = 5 ∨ 5 = 17 := .inr (.inl rfl)
  have x := adjoin h g p f
    (cutoff (mul_dvd_mul_right (by decide) _) clear p k)
  have q : 256 * (u * 5) ∣ 119297^(4 * d) - 1 := by
    rw [show 4 * d = 2 * d * 2 by ring, pow_mul, ← mul_assoc]; exact square (by positivity) p f
  have e : 17 ∣ 119297^(4 * d) + 1 :=
    Prime19457.extend (by decide : 17 ∣ 119297^4 + 1) o
  have j : Nat.gcd (4 * d) 8 ∣ 4 := by
    rw [show 8 = 4 * 2 by rfl, Nat.gcd_mul_left, (Nat.coprime_two_right.mpr o).gcd_eq_one]
  have b : 17 = 3 ∨ 17 = 5 ∨ 17 = 17 := .inr (.inr rfl)
  refine ⟨adjoin b x q e
    (cutoff (dvd_of_eq (by ring)) clear q j), ?_⟩
  rw [show 8 * d = 4 * d * 2 by ring, pow_mul, ← mul_assoc]
  exact square (by positivity) q e

/-- The two relevant primes occur exactly once in p^8 - 1. -/
private theorem once (b : l = 5 ∨ l = 17) (a : ¬l ∣ d) :
    ¬l^2 ∣ 119297^(8 * d) - 1 := by
  have p : l.Prime := by rcases b with rfl|rfl <;> decide
  have h : l^2 ∣ (119297^8)^l - 1 := by rcases b with rfl|rfl <;> decide
  intro e
  rw [pow_mul] at e
  have z := Nat.dvd_gcd h e
  rw [Nat.pow_sub_one_gcd_pow_sub_one, (p.coprime_iff_not_dvd.mpr a).gcd_eq_one, pow_one] at z
  exact (show ¬l^2 ∣ 119297^8 - 1 by rcases b with rfl|rfl <;> decide) z

theorem grow (b : l = 5 ∨ l = 17) (g : Gate 128 119297 (v * l))
    (p : 256 * (v * l) ∣ 119297^(8 * d) - 1) (k : ℕ) (a : k = 0 ∨ ¬l ∣ d) :
    Gate 128 119297 (v * l^(k + 1)) ∧
      256 * (v * l^(k + 1)) ∣ 119297^(8 * (d * l^k)) - 1 := by
  rcases a with rfl|h
  · simpa using And.intro g p
  have t : l.Prime := by rcases b with rfl|rfl <;> decide
  have m : Raise 128 119297 v l (8 * d) := by
    rw [← mul_assoc] at p
    refine ⟨t, ?_, p, once b h⟩
    apply Nat.Coprime.symm
    apply t.coprime_iff_not_dvd.mpr
    intro e
    apply once b h
    rw [sq]
    exact (mul_dvd_mul e (dvd_refl _)).trans p
  rw [← mul_assoc 8]
  exact ⟨g.powers m k, (m.step g.prime k).1⟩

theorem powers (g : Gate 128 119297 u) (t : u ∣ 119297^d + 1) (o : Odd d)
    (clear : u.Coprime ((119297^4 - 1) / 3))
    (j k : ℕ) (h : j ≤ 1 ∨ ¬5 ∣ d) (r : k ≤ 1 ∨ ¬17 ∣ d) :
    Gate 128 119297 (u * 5^j * 17^k) := by
  obtain ⟨w, p⟩ := both g t o clear
  rw [mul_right_comm u 5 17] at w p
  obtain ⟨x, q⟩ := grow (.inl rfl) w p (j - 1) (h.imp_left fun z => by omega)
  rw [mul_right_comm u 17] at x q
  have a : k - 1 = 0 ∨ ¬17 ∣ d * 5^(j - 1) := by
    rcases r with z|z
    · exact .inl (by omega)
    have b : Nat.Prime 17 := by decide
    exact .inr fun f => (b.dvd_mul.mp f).elim z
      (fun e => (by decide : ¬17 ∣ 5) (b.dvd_of_dvd_pow e))
  apply restrict (grow (.inr rfl) x q (k - 1) a).1
  exact mul_dvd_mul (mul_dvd_mul (dvd_refl _) (pow_dvd_pow _ (by omega))) (pow_dvd_pow _ (by omega))

end Fault.Lattice.Uniform
