import GridFault.Families.Scan
import GridFault.Parity.Classification

/-!
# A shared transfer criterion for the three primes at side 128

The simple poles at 19457 and 119297 and the possible double pole at
257 yield the same normalized conclusion. For the latter case we may
have to multiply the entire array by 257 before reduction.
-/

noncomputable section

namespace Fault.Lattice.Prime19457
theorem prime : Nat.Prime 19457 := by
  have h : ∀ t : ℕ, t < 140 → 2 ≤ t → ¬t ∣ 19457 := by decide +kernel
  apply Nat.prime_def_le_sqrt.mpr
  exact ⟨by decide, fun m l k => h m (lt_of_le_of_lt k (Nat.sqrt_lt.mpr (by decide))) l⟩

end Fault.Lattice.Prime19457

namespace Fault.Lattice.Base.N128
open Arithmetic Grid Deep

def Detected (p : ℕ) (g : Grid.Field 126 (126 + 1)) := ∀ (i : Row 126) (j : Axis 126),
    Gap (i.val + 1) j.val ∨ Light g i j p ∨ Lit g i j p

theorem simple_case {p : ℕ} (hp : p.Prime) (hs : simple denom p = true)
    (obs : ∀ i j, Pass p array128 i j) : Detected p (realize denom array128) := by
  intro i j
  have v := obs i j
  by_cases t : (p : ℤ) ∣ T array128 i j
  · exact .inl (v.2.2 t)
  exact .inr (.inl (to_light _ _ hp positive hs v.1 v.2.1 t))

theorem double_case {d w : ℤ} {a : Data 126}
    (hd : 0 < d) (e : d = 257 * w) (hs : simple w 257 = true)
    (h : ∀ i j, Pass (257^2) a i j) : Detected 257 (realize d a) := by
  simp only [simple, decide_eq_true_eq] at hs
  intro i j
  have v := h i j
  have b : (d : ℝ) ≠ 0 := (Int.cast_pos.mpr hd).ne'
  have r : (d : ℝ) = 257 * w := by exact_mod_cast e
  have aux (k : ℤ) (x : ℝ) (c : (2 * d : ℝ) * x = k) : (2 * w : ℝ) * (257 * x) = k := by
    rw [← c, r]; ring
  have A : (2 * d : ℝ) * blend (realize d a) 1 1 i j = ↑(H a i j) := by
    simp only [H, realize, blend, flipX, flipY, Int.cast_add]; field_simp; ring
  have B : (2 * d : ℝ) * blend (realize d a) (-1) (-1) i j = ↑(V a i j) := by
    simp only [V, realize, blend, flipX, flipY, Int.cast_add, Int.cast_sub]; field_simp; ring
  have C : (2 * d : ℝ) * blend (realize d a) 1 (-1) i j = ↑(T a i j) := by
    simp only [T, realize, blend, flipX, flipY, Int.cast_add, Int.cast_sub]; field_simp; ring
  by_cases ht : (257 : ℤ)^2 ∣ T a i j
  · exact .inl (v.2.2 ht)
  right
  have cut (k : ℤ) (x : ℝ) (c : (2 * d : ℝ) * x = k) (h : (257 : ℤ) ∣ k) :
      ∃ g : ℤ, k = 257 * g ∧ ((2 * w : ℤ) : ℝ) * x = g := by
    obtain ⟨g, rfl⟩ := h
    refine ⟨g, rfl, ?_⟩
    push_cast at *
    rw [r] at c
    linarith only [c]
  have reg (k : ℤ) (x : ℝ) (c : (2 * d : ℝ) * x = k) (h : (257 : ℤ)^2 ∣ k) : Regular 257 x := by
    obtain ⟨g, l, u⟩ := cut _ _ c (dvd_trans (by norm_num : (257 : ℤ) ∣ 257^2) h)
    rw [l, sq, mul_dvd_mul_iff_left (by decide : (257 : ℤ) ≠ 0)] at h
    exact denom_ok prime257 hs.1 hs.2 h u
  by_cases t : (257 : ℤ) ∣ T a i j
  · obtain ⟨g, l, u⟩ := cut _ _ C t
    rw [l, sq, mul_dvd_mul_iff_left (by decide : (257 : ℤ) ≠ 0)] at ht
    exact .inl ⟨reg _ _ A v.1, reg _ _ B v.2.1, denom_pole prime257 hs.1 hs.2 ht u⟩
  refine .inr ⟨(Regular.nat 257 257).mul (reg _ _ A v.1),
    (Regular.nat 257 257).mul (reg _ _ B v.2.1), denom_pole prime257 hs.1 hs.2 t ?_⟩
  push_cast
  exact aux _ _ C

variable {m u d P : ℕ} {f : Grid.Field m (m + 1)} {g : Grid.Field 126 (126 + 1)}

theorem bridge_of_gate {N p : ℕ} (q : Gate N p u) : Bridge N p u := by
  refine ⟨q.prime, q.odd, q.prime.coprime_iff_not_dvd.mpr q.not_div, ?_⟩
  intro x y f g s a t l e i j
  obtain ⟨K, inst, cp, w, v⟩ := q.has_field
  have g₀ : (u : K) ≠ 0 := mt (CharP.cast_eq_zero_iff K p _).mp q.not_div
  exact (Regular.nat p p).mul (transfer q (clear_of_confined v g₀ q.confined) s a t l e i j)

theorem single (a : Green f) (b : Green g) (n : m + 2 = 128 * u) (h : m + 2 = 2 * d)
    (q : Gate 128 P u) (obs : Detected P g) :
    Spectrum (fun p => p = P) d (wired f 1 1) (wired f (-1) (-1)) (wired f 1 (-1)) := by
  intro i lo hi j hj
  have o := q.odd
  have hd : d % 128 = 64 := by obtain ⟨k, rfl⟩ := o; omega
  have case0 : i % 128 = 0 ∨ Gap (i % 128) (j % 128) → Miss d i j ∧ i % 4 ≠ 2 := by
    unfold Gap Miss
    omega
  by_cases z : i % 128 = 0 ∨ Gap (i % 128) (j % 128)
  · exact ⟨fun e => (e (case0 z).1).elim, fun r => ((case0 z).2 r).elim⟩
  let x : Row 126 := ⟨i % 128 - 1, by omega⟩
  let y : Axis 126 := ⟨j % 128, Nat.mod_lt _ (by decide)⟩
  have ri : i % 128 = x.val + 1 := by
    have l : i % 128 ≠ 0 := fun h => z (.inl h)
    change i % 128 = i % 128 - 1 + 1
    omega
  have l := (obs x y).resolve_left (fun e => z (.inr (by rw [ri]; exact e)))
  obtain ⟨K, inst, cp, w, v⟩ := q.has_field
  have g₀ : (u : K) ≠ 0 := mt (CharP.cast_eq_zero_iff K P _).mp q.not_div
  have s : Seen P (wired f 1 1 i j / wired f 1 (-1) i j)
      (wired f (-1) (-1) i j / wired f 1 (-1) i j) := by
    rcases l with l | l
    · exact Lattice.propagate (z := 126) q (clear_of_confined v g₀ q.confined)
        a b n i j lo (by omega) (by omega) ri (t := y) (by rfl) l
    exact Deep.propagate (z := 126) (bridge_of_gate q) a b n i j lo
      (by omega) (by omega) ri (t := y) (by rfl) l
  exact ⟨fun _ => ⟨_, rfl, s⟩, by rintro _ p rfl; exact s⟩

theorem from_single (b : Green g) (c : Detected P g) (n : m + 2 = 128 * u)
    (q : Gate 128 P u) : Claim m := by
  obtain ⟨f, h⟩ := green_exists m
  have e : m + 2 = 2 * (64 * u) := by omega
  have v : Palette (fun p => p = P) (2 * (↑(64 * u : ℕ) : ℝ)) := by
    have := q.pos
    refine ⟨by positivity, ⟨(↑(64 * u : ℕ) : ℝ), Regular.nat .., by simp⟩, ⟨_, rfl⟩, ?_⟩
    rintro t rfl
    exact_mod_cast Nat.not_dvd_of_pos_of_lt (by decide : 0 < 2) (show 2 < t by have := q.large; omega)
  have r := h.quarter e (by have := q.pos; omega)
  have l := Q2.classified _ _ _ _ (by omega) (by have := q.pos; omega) r
  exact even_certified h e v l (single h b n e q c)

end Fault.Lattice.Base.N128

namespace Fault.Grid
open Lattice Lattice.Base Lattice.Base.N128

variable {m u : ℕ}

/-- The side-128 test at the prime 19457. -/
theorem grid128_gate (n : m + 2 = 128 * u) (q : Gate 128 19457 u) : Claim m :=
  from_single (to_green exact_grid)
    (simple_case q.prime (by decide +kernel) fun i j => (residues i j).1) n q

/-- The side-128 test at the prime 257. -/
theorem grid128_gate257 (n : m + 2 = 128 * u) (q : Gate 128 257 u) : Claim m :=
  from_single (to_green exact_grid)
    (double_case (w := denom / 257) positive (by decide +kernel) (by decide +kernel)
      fun i j => (residues i j).2.2.1) n q

end Fault.Grid

/- The two spectral conditions cannot by themselves prove the universal claim. -/
namespace Fault.Lattice
open Deep
set_option maxRecDepth 60000
set_option maxHeartbeats 4000000

local instance p257 : Fact (Nat.Prime 257) := ⟨Deep.prime257⟩
local instance p19457 : Fact (Nat.Prime 19457) := ⟨Prime19457.prime⟩

theorem failed257 {u : ℕ} (d : 3 ∣ u) (g : Gate 128 257 u) : False := by
  let K := AlgebraicClosure (ZMod 257)
  obtain ⟨y, hy, ht⟩ := tr_onto (-1 : K)
  unfold tr at ht
  have eq : y^2 + y + 1 = 0 := by
    field_simp at ht
    linear_combination ht
  have cube : y^3 = 1 := by linear_combination (y - 1) * eq
  have ny : y^256 ≠ 1 := by
    rw [show 256 = 3 * 85 + 1 by decide, pow_succ, pow_mul, cube, one_pow, one_mul]
    rintro rfl
    have h : (3 : K) = 0 := by linear_combination eq
    exact (by decide : ¬257 ∣ 3) ((CharP.cast_eq_zero_iff K 257 3).mp (by simpa using h))
  let f : ZMod 257 →+* K := ZMod.castHom (show 257 ∣ 257 from dvd_refl _) K
  let x := f 76
  have a : x^128 = -1 := by
    change (f 76)^128 = -1
    rw [← map_pow, show (76 : ZMod 257)^128 = -1 by decide +kernel, map_neg, map_one]
  have c : x + x⁻¹ = 5 := by
    change f 76 + (f 76)⁻¹ = 5
    rw [← map_inv₀, ← map_add, show (76 : ZMod 257) + 76⁻¹ = 5 by
      rw [show (76 : ZMod 257)⁻¹ = 186 from inv_eq_of_mul_eq_one_right (by decide +kernel)]
      decide +kernel]
    exact_mod_cast map_natCast f 5
  have b : x^(128 * u) = -1 := by rw [pow_mul, a, g.odd.neg_one_pow]
  have l : x^(2 * (128 * u)) = 1 := by rw [mul_comm, pow_mul, b]; norm_num
  have r := one_if_multiple cube (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right d 128) 2)
  exact ny (g.confined x y l r (.inl b) (by rw [ht, c]; norm_num)).2

theorem failed19457 {u : ℕ} (d : 19 ∣ u) (g : Gate 128 19457 u) : False := by
  obtain ⟨k, rfl⟩ := d
  have o : Odd k := (Nat.odd_mul.mp g.odd).2
  have a : (4540 : ZMod 19457)^(128 * (19 * k)) = -1 := by
    rw [← mul_assoc, pow_mul, show (4540 : ZMod 19457)^(128 * 19) = -1 by decide +kernel, o.neg_one_pow]
  have b : (9616 : ZMod 19457)^(128 * (19 * k)) = -1 := by
    rw [← mul_assoc, pow_mul, show (9616 : ZMod 19457)^(128 * 19) = -1 by decide +kernel, o.neg_one_pow]
  have h := g.confined (4540 : ZMod 19457) 9616 (by rw [mul_comm, pow_mul, a]; norm_num)
    (by rw [mul_comm, pow_mul, b]; norm_num) (.inl a) (by
      rw [show (4540 : ZMod 19457)⁻¹ = 30 from inv_eq_of_mul_eq_one_right (by decide +kernel),
        show (9616 : ZMod 19457)⁻¹ = 5275 from inv_eq_of_mul_eq_one_right (by decide +kernel)]
      decide +kernel)
  exact (by decide +kernel : (4540 : ZMod 19457)^256 ≠ 1) h.1

theorem joint_failure {u : ℕ} (h : 57 ∣ u) : ¬(Gate 128 257 u ∨ Gate 128 19457 u) :=
  fun e => e.elim (failed257 (dvd_trans (by decide) h)) (failed19457 (dvd_trans (by decide) h))

end Fault.Lattice
