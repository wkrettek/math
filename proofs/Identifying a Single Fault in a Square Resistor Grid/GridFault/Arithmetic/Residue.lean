import GridFault.Arithmetic.Tile
import GridFault.Parity.Path

/-!
# Simple poles and the residue at the base square
-/

noncomputable section

/- The prime-index trace polynomial reduces to Frobenius, coefficient by coefficient. -/
namespace Fault.Lattice.Deep
open Arithmetic Arithmetic.Q2 Polynomial Finset

variable {K : Type*} [Field K] {p : ℕ}

def tr (x : K) := x + x⁻¹

theorem tr_pow (x : K) (hx : x ≠ 0) (n : ℕ) : Q (tr x) n = tr (x^n) := by
  induction n using twoStep with
  | z => simp [tr]; ring
  | s => simp
  | h n a b =>
    rw [Q2step, b, a]
    simp only [tr, pow_succ, mul_inv_rev]
    linear_combination (x^n + (x^n)⁻¹) * (mul_inv_cancel₀ hx)

def quad (z : K) := C (1 : K) * X ^ 2 + C (-z) * X + C 1

theorem quad_deg (z : K) : (quad z).degree = 2 := degree_quadratic one_ne_zero

theorem tr_onto [IsAlgClosed K] (z : K) : ∃ x : K, x ≠ 0 ∧ tr x = z := by
  obtain ⟨x, h⟩ := IsAlgClosed.exists_root (quad z) (by rw [quad_deg]; decide)
  simp only [IsRoot, quad, eval_add, eval_mul, eval_pow, eval_C, eval_X] at h
  have hx : x ≠ 0 := by intro e; simp [e] at h
  refine ⟨x, hx, ?_⟩
  unfold tr
  field_simp
  linear_combination h

theorem q_char [Fact p.Prime] [CharP K p] [IsAlgClosed K] (z : K) : Q z p = z^p := by
  obtain ⟨x, hx, rfl⟩ := tr_onto z
  rw [tr_pow x hx]
  simp only [tr, add_pow_char, inv_pow]

theorem q_div [Fact p.Prime] : (p : ℤ[X]) ∣ Q X p - X^p := by
  let F := AlgebraicClosure (ZMod p)
  let f : ℤ →+* F := Int.castRingHom _
  have m : (Q X p - X^p : ℤ[X]).map f = 0 := by
    change mapRingHom f _ = 0
    rw [_root_.map_sub, mapQ, _root_.map_pow]
    change Q (X.map f) p - X.map f ^ p = 0
    rw [Polynomial.map_X]
    apply Polynomial.funext
    intro z
    change evalRingHom z _ = evalRingHom z _
    rw [_root_.map_sub, mapQ, _root_.map_pow, _root_.map_zero, show evalRingHom z X = z from eval_X, q_char, sub_self]
  rw [show (p : ℤ[X]) = C (p : ℤ) by rw [_root_.map_natCast], C_dvd_iff_dvd_coeff]
  intro i
  apply (CharP.intCast_eq_zero_iff F p _).mp
  change f _ = 0
  rw [← coeff_map, m, coeff_zero]

end Fault.Lattice.Deep

/- A common multiplier theorem for second-order information on all square grids. -/
namespace Fault.Lattice.Deep
open Arithmetic Arithmetic.Q2 Polynomial Finset

variable {K : Type} [Field K] {p m u N D : ℕ}

theorem root_exists [IsAlgClosed K] [CharP K p] (hp : p.Prime) (hn : 0 < m)
    (hc : p.Coprime m) : ∃ r : K, Root m r := by
  have hz : (m : K) ≠ 0 := mt (CharP.cast_eq_zero_iff K p m).mp
    (hp.coprime_iff_not_dvd.mp hc)
  letI : NeZero (m : K) := ⟨hz⟩
  obtain ⟨z, hz'⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot K m
  exact ⟨z, hn, hz, hz'.pow_eq_one, fun _ a b => hz'.pow_ne_one_of_pos_of_lt a b⟩

structure Bridge (N p u : ℕ) : Prop where
  prime : p.Prime
  odd : Odd u
  unit : p.Coprime u
  project : ∀ {x y : ℝ} {f g : Tile ℝ}, Signs x y → Waves (N * u) x y f → Waves N x y g →
    Driven (N * u) x y f → Driven N x y g → ∀ i j,
      Regular p ((p : ℝ) * (f i j - meanScale u * g i j))

theorem Bridge.scale (q : Bridge N p u) :
    Regular p (meanScale u) ∧ Regular p (meanScale u)⁻¹ ∧ meanScale u ≠ 0 := by
  have t := q.prime.coprime_iff_not_dvd.mp q.unit
  have r : Regular p (u : ℝ)⁻¹ := by
    simpa using Regular.inv_int q.prime (mt Int.natCast_dvd_natCast.mp t)
  have := q.odd.pos
  unfold meanScale
  rw [inv_inv, ← inv_pow]
  exact ⟨r.pow 2, (Regular.nat p u).pow 2, by positivity⟩

end Fault.Lattice.Deep

/- Transferring a double pole of the Green array to the normalized current ratios. -/
namespace Fault.Lattice.Deep
open Arithmetic Finset

open Grid
variable {p u m z : ℕ} {g : Grid.Field z (z + 1)} {f : Grid.Field m (m + 1)}

def Lit (g : Grid.Field z (z + 1)) (i : Row z) (j : Axis z) (p : ℕ) :=
  Regular p ((p : ℝ) * blend g 1 1 i j) ∧ Regular p ((p : ℝ) * blend g (-1) (-1) i j) ∧
  Pole p ((p : ℝ) * blend g 1 (-1) i j)

private theorem factor_sign {x y} (s : Signs x y) (h : Bridge (z + 2) p u) (i j : ℕ) :
    let v := meanScale u * (x^(i / (z + 2)) * y^(j / (z + 2)))
    Regular p v ∧ Regular p v⁻¹ ∧ v ≠ 0 := by
  have a : x^(i / (z + 2)) * y^(j / (z + 2)) * (x^(i / (z + 2)) * y^(j / (z + 2))) = 1 := by
    rw [mul_mul_mul_comm, ← mul_pow, ← mul_pow, s.x2, s.y2, one_pow, one_pow, one_mul]
  have b : x^(i / (z + 2)) * y^(j / (z + 2)) ≠ 0 := by
    intro e
    rw [e, zero_mul] at a
    exact zero_ne_one a
  have c : (x^(i / (z + 2)) * y^(j / (z + 2)))⁻¹ = x^(i / (z + 2)) * y^(j / (z + 2)) :=
    mul_right_cancel₀ b ((inv_mul_cancel₀ b).trans a.symm)
  have e := ((s.regular p).1.pow (i / (z + 2))).mul ((s.regular p).2.pow (j / (z + 2)))
  obtain ⟨r, t, w⟩ := h.scale
  exact ⟨r.mul e, by rw [mul_inv, c]; exact t.mul e, mul_ne_zero w b⟩

private theorem projected_entry (q : Bridge (z + 2) p u)
    (a : Green f) (b : Green g) (n : m + 2 = (z + 2) * u) {x y} (s : Signs x y)
    (i j) (l : 0 < i) (hi : i < m + 2) (hj : j < m + 2)
    {r : Row z} {t : Axis z} (ri : i % (z + 2) = r.val + 1) (tj : j % (z + 2) = t.val) :
    Regular p ((p : ℝ) * wired f (-x) y i j -
      (meanScale u * (x^(i / (z + 2)) * y^(j / (z + 2)))) * (p * blend g (-x) y r t)) := by
  have w : Waves ((z + 2) * u) x y (lifted f x y) := by rw [← n]; exact lifted_wave f x y
  have src : Driven ((z + 2) * u) x y (lifted f x y) := by rw [← n]; exact drive_lifted a s
  have eq : lifted f x y i j = wired f (-x) y i j := by
    rw [lifted, repeat_at _ _ _ hi hj]
    simp [body, wired, l.ne']
  have obs : lifted g x y i j = x^(i / (z + 2)) * y^(j / (z + 2)) * blend g (-x) y r t := by
    have h : Waves (z + 2) x y (lifted g x y) := lifted_wave g x y
    rw [h.reduce i j, ri, tj, lifted_ix]
  have e := q.project s w (lifted_wave g x y) src (drive_lifted b s) i j
  rw [eq, obs] at e
  convert e using 1; ring

theorem propagate (q : Bridge (z + 2) p u)
    (a : Green f) (b : Green g) (n : m + 2 = (z + 2) * u)
    (i j) (l : 0 < i) (hi : i < m + 2) (hj : j < m + 2)
    {r : Row z} {t : Axis z} (ri : i % (z + 2) = r.val + 1) (tj : j % (z + 2) = t.val)
    (lit : Lit g r t p) :
    Seen p (wired f 1 1 i j / wired f 1 (-1) i j)
      (wired f (-1) (-1) i j / wired f 1 (-1) i j) := by
  have s₁ : Signs (-1) 1 := ⟨by norm_num, by norm_num, .inl rfl⟩
  have s₂ : Signs 1 (-1) := ⟨by norm_num, by norm_num, .inr rfl⟩
  have s₃ : Signs (-1) (-1) := ⟨by norm_num, by norm_num, .inl rfl⟩
  have h := projected_entry q a b n s₁ i j l hi hj ri tj
  have w := projected_entry q a b n s₂ i j l hi hj ri tj
  have u' := projected_entry q a b n s₃ i j l hi hj ri tj
  rw [neg_neg] at h u'
  obtain ⟨A, B, C⟩ := factor_sign s₃ q i j
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast q.prime.ne_zero
  rw [← mul_div_mul_left _ _ hp, ← mul_div_mul_left (wired f (-1) (-1) i j) _ hp]
  exact (lit.2.2.transfer A B C u').seen q.prime
    (regular_transfer lit.1 (factor_sign s₁ q i j).1 h)
    (regular_transfer lit.2.1 (factor_sign s₂ q i j).1 w)

end Fault.Lattice.Deep

/- Kernel-checkable mask for base 128. Only 21 folded positions and the zero cut are omitted. -/
namespace Fault.Lattice.Deep
open Arithmetic

open Grid Base

def holes : List (ℕ × ℕ) :=
  [(1, 0), (3, 35), (4, 51), (4, 60), (7, 7), (8, 7), (12, 26), (13, 49), (20, 62), (27, 1), (27, 58),
   (28, 16), (28, 43), (31, 40), (32, 63), (40, 36), (45, 34), (45, 59), (47, 52), (50, 8), (57, 25)]

def folded (i j : ℕ) := (min i (128 - i), min j (127 - j))

def dark (i j : ℕ) := i % 128 = 0 ∨ folded (i % 128) (j % 128) ∈ holes

def red (i j : ℕ) := i % 4 = 2 ∧ (j % 32 = 0 ∨ j % 32 = 9 ∨ j % 32 = 22 ∨ j % 32 = 31)

instance (i j : ℕ) : Decidable (red i j) := by unfold red; infer_instance

def test128 (a : Data 126) :=
  (List.ofFn (id : Row 126 → Row 126)).all fun i =>
    (List.ofFn (id : Axis 126 → Axis 126)).all fun j =>
      decide ((257 : ℤ) ∣ H a i j ∧ (257 : ℤ) ∣ V a i j ∧
        ((257 : ℤ) ∣ T a i j → folded (i.val + 1) j.val ∈ holes ∧ ¬red (i.val + 1) j.val))

def mask (g : Grid.Field 126 (126 + 1)) :=
  ∀ (i : Row 126) (j : Axis 126), Lit g i j 257 ∨
    (folded (i.val + 1) j.val ∈ holes ∧ ¬red (i.val + 1) j.val)

theorem prime257 : Nat.Prime 257 := by decide +kernel

theorem test_mask {d w : ℤ} {a : Data 126} (hd : grid d a = true)
    (e : d = 257 * w) (hw : simple w 257 = true)
    (h : test128 a = true) : mask (realize d a) := by
  simp only [grid, Bool.and_eq_true, decide_eq_true_eq] at hd
  simp only [test128, List.all_eq_true, List.mem_ofFn, id_eq, decide_eq_true_eq] at h
  simp only [simple, decide_eq_true_eq] at hw
  intro i j
  obtain ⟨hh, hv, o⟩ := h i ⟨i, rfl⟩ j ⟨j, rfl⟩
  by_cases t : (257 : ℤ) ∣ T a i j
  · exact .inr (o t)
  left
  have b : (d : ℝ) ≠ 0 := (Int.cast_pos.mpr hd.1).ne'
  have r : (d : ℝ) = 257 * w := by exact_mod_cast e
  refine ⟨denom_ok prime257 hw.1 hw.2 hh ?_, denom_ok prime257 hw.1 hw.2 hv ?_,
    denom_pole prime257 hw.1 hw.2 t ?_⟩
  all_goals
    simp only [H, V, T, realize, blend, flipX, flipY, Int.cast_mul, Int.cast_add, Int.cast_sub,
      Int.cast_ofNat, Nat.cast_ofNat]
    field_simp
    rw [r]
    ring

end Fault.Lattice.Deep
