import GridFault.Arithmetic.Residue

/-!
# Detecting poles of order at least two by projection
-/

noncomputable section

/- Changing a trace by a multiple of p changes its prime-index trace by a multiple of p². -/
namespace Fault.Lattice.Deep
open Arithmetic Arithmetic.Q2 Polynomial Finset

variable {R : Type*} [CommRing R] {p : ℕ}

def substZ (x : R) : ℤ[X] →+* R := eval₂RingHom (Int.castRingHom R) x

@[simp] theorem sX (x : R) : substZ x X = x := eval₂_X _ _

@[simp] theorem sC (x : R) (a : ℤ) : substZ x (C a) = a :=
  eval₂_C (Int.castRingHom R) _

theorem compatible (x y : R) (r : ℤ[X]) :
    x - y ∣ substZ x r - substZ y r := by
  induction r using Polynomial.induction_on with
  | C a => simp
  | add r t hr ht =>
    rw [_root_.map_add, _root_.map_add, add_sub_add_comm]
    exact dvd_add hr ht
  | monomial n a _ =>
    simp only [_root_.map_mul, _root_.map_pow, sX, sC, ← mul_sub]
    exact dvd_mul_of_dvd_right (sub_dvd_pow_sub_pow x y _) _

theorem first_order (b c : R) (n : ℕ) :
    ∃ u, (b + c)^(n + 1) = b^(n + 1) + (n + 1 : R) * c * b^n + c * c * u := by
  induction n with
  | zero => exact ⟨0, by simp⟩
  | succ n ih =>
    obtain ⟨u, e⟩ := ih
    refine ⟨(n + 1 : R) * b^n + (b + c) * u, ?_⟩
    rw [pow_succ (b + c), e, Nat.cast_succ, pow_succ b, pow_succ b]
    ring

theorem gain [hp : Fact p.Prime] (b c : R) :
    ∃ a, Q (b + p * c) p - Q b p = (p : R) * p * a := by
  obtain ⟨g, h⟩ := q_div (p := p)
  have aux (x : R) : Q x p - x^p = p * substZ x g := by
    have e := congrArg (substZ x) h
    rwa [_root_.map_sub, mapQ, _root_.map_pow, sX, _root_.map_mul, _root_.map_natCast] at e
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hp.out.ne_zero
  obtain ⟨u, hu⟩ := first_order b (p * c) m
  change p = m + 1 at hm
  rw [← Nat.cast_add_one, ← hm] at hu
  obtain ⟨v, hv⟩ := compatible (b + p * c) b g
  refine ⟨c * b^m + c * c * u + c * v, ?_⟩
  linear_combination aux (b + p * c) - aux b + hu + (p : R) * hv

theorem carry_exists [Fact p.Prime] :
    (p : ℤ[X]) ∣ Q X p + Q (4 - X) p - 4 := by
  let F := AlgebraicClosure (ZMod p)
  let f : ℤ →+* F := Int.castRingHom _
  have m : (Q X p + Q (4 - X) p - 4 : ℤ[X]).map f = 0 := by
    change mapRingHom f _ = 0
    rw [_root_.map_sub, _root_.map_add, mapQ, mapQ, _root_.map_sub, map_ofNat]
    apply Polynomial.funext
    intro z
    change evalRingHom z _ = evalRingHom z _
    rw [_root_.map_sub, _root_.map_add, mapQ, mapQ, _root_.map_sub, map_ofNat,
      _root_.map_zero, q_char, q_char, ← add_pow_char, add_sub_cancel, sub_eq_zero]
    exact map_ofNat (frobenius F p) 4
  rw [show (p : ℤ[X]) = C (p : ℤ) by rw [_root_.map_natCast], C_dvd_iff_dvd_coeff]
  intro i
  apply (CharP.intCast_eq_zero_iff F p _).mp
  change f _ = 0
  rw [← coeff_map, m, coeff_zero]

end Fault.Lattice.Deep

/- Iterating the trace map isolates one polynomial over the integers, independent of the grid size. -/
namespace Fault.Lattice.Deep
open Arithmetic Arithmetic.Q2 Polynomial Finset

variable {R S : Type*} [CommRing R] [CommRing S] {p : ℕ} [Fact p.Prime]

theorem subst_map (f : R →+* S) (x : R) (g : ℤ[X]) :
    f (substZ x g) = substZ (f x) g := by
  have e : f.comp (substZ x) = substZ (f x) :=
    Polynomial.ringHom_ext (by intro a; simp) (by simp)
  exact DFunLike.congr_fun e g

def orbit (p : ℕ) (z : R) : ℕ → R
| 0 => z
| k + 1 => Q (orbit p z k) p

omit [Fact p.Prime] in
theorem orbit_map (f : R →+* S) (z : R) (k : ℕ) :
    f (orbit p z k) = orbit p (f z) k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [orbit, mapQ, ih, orbit]

def digit (p : ℕ) [Fact p.Prime] : ℤ[X] := (carry_exists (p := p)).choose

theorem digit_spec (x : R) :
    Q x p + Q (4 - x) p - 4 = p * substZ x (digit p) := by
  have h := congrArg (substZ x) (carry_exists (p := p)).choose_spec
  rw [_root_.map_sub, _root_.map_add, mapQ, mapQ, _root_.map_sub, map_ofNat,
    sX, _root_.map_mul, _root_.map_natCast] at h
  exact h

theorem div_iter (x : R) (k : ℕ) :
    ∃ a, orbit p x k + orbit p (4 - x) k - 4 = p * a := by
  induction k with
  | zero => exact ⟨0, by simp [orbit]⟩
  | succ k ih =>
    obtain ⟨a, ha⟩ := ih
    let b := orbit p x k
    have e : orbit p (4 - x) k = 4 - b + p * a := by unfold b; linear_combination ha
    obtain ⟨v, hv⟩ := gain (p := p) (4 - b) a
    refine ⟨substZ b (digit p) + p * v, ?_⟩
    rw [orbit, orbit, e]
    change Q b p + _ - 4 = _
    linear_combination digit_spec (p := p) b + hv

theorem digit_iter (x : R) (k : ℕ) :
    ∃ v, orbit p x (k + 1) + orbit p (4 - x) (k + 1) - 4 =
      p * (substZ (orbit p x k) (digit p) + p * v) := by
  obtain ⟨a, ha⟩ := div_iter (p := p) x k
  let b := orbit p x k
  have e : orbit p (4 - x) k = 4 - b + p * a := by unfold b; linear_combination ha
  obtain ⟨v, hv⟩ := gain (p := p) (4 - b) a
  refine ⟨v, ?_⟩
  rw [orbit, orbit, e]
  change Q b p + _ - 4 = _
  linear_combination digit_spec (p := p) b + hv

theorem orbit_zero {K : Type} [Field K] [IsAlgClosed K] [CharP K p]
    (x : K) (k : ℕ) (g : ℤ[X]) (e : substZ (orbit p x k) g = 0) :
    substZ x g = 0 := by
  induction k with
  | zero => exact e
  | succ k ih =>
    rw [orbit, q_char] at e
    apply ih
    apply (frobenius K p).injective
    rw [_root_.map_zero, subst_map]
    exact e

end Fault.Lattice.Deep

/- Integral trace polynomials act by adding the two cyclic shifts on a periodic array. -/
namespace Fault.Lattice.Deep
open Arithmetic Arithmetic.Q2 Polynomial Finset

variable {R : Type} [CommRing R] {m k : ℕ} {f : Tile R}

def axis (m : ℕ) : Module.End ℤ (Tile R) where
  toFun f := fun i j => f (i + 1) j + f (i + (m - 1)) j
  map_add' f g := by ext i j; simp only [Pi.add_apply]; ring
  map_smul' a f := by ext i j; simp only [Pi.smul_apply, RingHom.id_apply, smul_add]

def act (m : ℕ) (g : ℤ[X]) (f : Tile R) := ((aeval (axis (R := R) m)) g) f

theorem a_add (m : ℕ) (g h : ℤ[X]) (f : Tile R) :
    act m (g + h) f = act m g f + act m h f := by
  simp only [act, _root_.map_add, LinearMap.add_apply]

theorem a_sub (m : ℕ) (g h : ℤ[X]) (f : Tile R) :
    act m (g - h) f = act m g f - act m h f := by
  simp only [act, _root_.map_sub, LinearMap.sub_apply]

theorem a_mul (m : ℕ) (g h : ℤ[X]) (f : Tile R) :
    act m (g * h) f = act m g (act m h f) := by
  simp only [act, _root_.map_mul, Module.End.mul_apply]

theorem a_c (m : ℕ) (a : ℤ) (f : Tile R) (i j : ℕ) :
    act m (C a) f i j = (a : R) * f i j := by
  simp only [act, aeval_C, Algebra.algebraMap_eq_smul_one, LinearMap.smul_apply,
    Module.End.one_apply, Pi.smul_apply]
  simp only [zsmul_eq_mul]

theorem a_nat (m : ℕ) (a : ℕ) (f : Tile R) (i j : ℕ) :
    act m a f i j = (a : R) * f i j := by
  rw [← _root_.map_natCast (C : ℤ →+* ℤ[X]), a_c, Int.cast_natCast]

theorem a_X (m : ℕ) (f : Tile R) (i j : ℕ) :
    act m X f i j = f (i + 1) j + f (i + (m - 1)) j := by
  rw [act, aeval_X]; rfl

theorem a_four (m : ℕ) (f : Tile R) (i j : ℕ) :
    act m 4 f i j = 4 * f i j := by simpa using a_nat m 4 f i j

theorem a_two (m : ℕ) (f : Tile R) (i j : ℕ) :
    act m 2 f i j = 2 * f i j := by simpa using a_nat m 2 f i j

theorem poly_ind {P : ℤ[X] → Prop}
    (c : ∀ a, P (C a)) (h : ∀ g r, P g → P r → P (g + r))
    (s : ∀ g, P g → P (X * g)) (g : ℤ[X]) : P g := by
  induction g using Polynomial.induction_on with
  | C a => exact c a
  | add g r x y => exact h g r x y
  | monomial n a ih =>
    rw [pow_succ, ← mul_assoc, mul_comm _ X]
    exact s _ ih

theorem a_period (hf : Period m f) (g : ℤ[X]) : Period m (act m g f) := by
  induction g using poly_ind with
  | c a => constructor <;> intro i j <;> simp only [a_c, hf.1, hf.2]
  | h g r x y => rw [a_add]; constructor <;> intro i j <;>
      simp only [Pi.add_apply, x.1, x.2, y.1, y.2]
  | s g e =>
    rw [a_mul]
    constructor
    · intro i j
      simp only [a_X, Nat.add_right_comm i m, e.1]
    · intro i j
      simp only [a_X, e.2]

end Fault.Lattice.Deep

/- A complete Frobenius cycle returns both translates to the original neighbours. -/
namespace Fault.Lattice.Deep
open Arithmetic Arithmetic.Q2 Polynomial Finset

variable {R : Type} [CommRing R] {m k p : ℕ} {f : Tile R} {g : ℤ[X]}

def Moves (R : Type) [CommRing R] (m k : ℕ) (g : ℤ[X]) :=
  ∀ (f : Tile R), Period m f → ∀ i j, act m g f i j = f (i + k) j + f (i + (m - 1) * k) j

theorem moves_q (hm : 0 < m) (h : Moves R m k g) (a : ℕ) : Moves R m (k * a) (Q g a) := by
  induction a using twoStep with
  | z =>
    intro f _ i j
    rw [Q0, a_two]
    simp [two_mul]
  | s => simpa using h
  | h a u v =>
    intro f hf i j
    have e (t : ℕ) : f (t + m * k) j = f t j :=
      step_mul (f := fun i => f i j) (fun i => hf.1 i j) t k
    have b : k + (m - 1) * k = m * k := by
      nth_rw 2 [show m = m - 1 + 1 by omega]
      ring
    rw [Q2step, a_sub, Pi.sub_apply, Pi.sub_apply, a_mul, h _ (a_period hf _), v _ hf, v _ hf, u _ hf]
    rw [show i + k + k * (a + 1) = i + k * (a + 2) by ring,
      show i + (m - 1) * k + (m - 1) * (k * (a + 1)) = i + (m - 1) * (k * (a + 2)) by ring,
      show i + k + (m - 1) * (k * (a + 1)) = i + (m - 1) * (k * a) + m * k by rw [← b]; ring,
      show i + (m - 1) * k + k * (a + 1) = i + k * a + m * k by rw [← b]; ring, e, e]
    ring

theorem moves_orbit (hm : 0 < m) (p k : ℕ) : Moves R m (p^k) (orbit p X k) := by
  induction k with
  | zero => intro f _ i j; simp [orbit, a_X]
  | succ k ih => rw [orbit, pow_succ]; exact moves_q hm ih p

theorem a_return (hf : Period m f) (hm : 0 < m) (h : p^k ≡ 1 [MOD m]) :
    act m (orbit p X k) f = act m X f := by
  ext i j
  rw [moves_orbit hm p k f hf, a_X]
  have r (a b : ℕ) (e : a ≡ b [MOD m]) : f a j = f b j := by
    rw [← step_mod (f := fun i => f i j) (fun i => hf.1 i j) a, show a % m = b % m from e]
    exact step_mod (f := fun i => f i j) (fun i => hf.1 i j) b
  have v := h.mul_left (m - 1)
  rw [mul_one] at v
  rw [r _ _ (h.add_left i), r _ _ (v.add_left i)]

end Fault.Lattice.Deep

/- For any rational grid array with integral forcing away from p, the polar part after scaling by p
obeys the carry equation. -/
namespace Fault.Lattice.Deep
open Arithmetic Arithmetic.Q2 Polynomial Finset

variable {m p : ℕ} {f : Tile ℝ}

def flipA {R : Type} (f : Tile R) : Tile R := fun i j => f j i

theorem flip_period {R : Type} {f : Tile R} (h : Period m f) : Period m (flipA f) :=
  ⟨fun i j => h.2 j i, fun i j => h.1 j i⟩

def lap (m : ℕ) (f : Tile ℝ) (i j : ℕ) :=
  4 * f i j - (f (i + 1) j + f (i + (m - 1)) j) - (f i (j + 1) + f i (j + (m - 1)))

theorem lap_f (hf : Period m f) (hm : 0 < m)
    (hg : ∀ i j, Regular p (force f i j)) (i j : ℕ) : Regular p (lap m f i j) := by
  have e : force f (i + (m - 1)) (j + (m - 1)) = lap m f i j := by
    unfold force lap
    rw [show i + (m - 1) + 1 = i + m by omega, show j + (m - 1) + 1 = j + m by omega,
      show i + (m - 1) + 2 = i + 1 + m by omega, show j + (m - 1) + 2 = j + 1 + m by omega]
    simp only [hf.1, hf.2]; ring
  rw [← e]
  exact hg _ _

theorem lap_poly (h : ∀ i j, Regular p (lap m f i j)) (g : ℤ[X]) (i j : ℕ) :
    Regular p (lap m (flipA (act m g (flipA f))) i j) := by
  induction g using poly_ind generalizing i j with
  | c a =>
    convert (Regular.int p a).mul (h i j) using 1
    simp only [lap, flipA, a_c]; ring
  | h g r u v =>
    convert (u i j).add (v i j) using 1
    simp only [lap, flipA, a_add, Pi.add_apply]; ring
  | s g u =>
    convert (u i (j + 1)).add (u i (j + (m - 1))) using 1
    simp only [lap, flipA, a_mul, a_X, Nat.add_right_comm j 1 (m - 1)]; ring

theorem alt_axis (h : ∀ i j, Regular p (lap m f i j)) (g : ℤ[X]) (i j : ℕ) :
    Regular p (act m (substZ (4 - X : ℤ[X]) g) f i j - act m g (flipA f) j i) := by
  induction g using poly_ind generalizing i j with
  | c a =>
    rw [sC, show (a : ℤ[X]) = C a from (_root_.map_intCast (C : ℤ →+* ℤ[X]) a).symm, a_c, a_c]
    simp only [flipA, sub_self]
    exact Regular.zero _
  | h g r u v =>
    rw [_root_.map_add, a_add, a_add]
    simp only [Pi.add_apply, add_sub_add_comm]
    exact (u _ _).add (v _ _)
  | s g u =>
    have v := lap_poly h g i j
    have b : Regular p 4 := by simpa using Regular.nat p 4
    convert (((b.mul (u i j)).sub (u (i + 1) j)).sub (u (i + (m - 1)) j)).add v using 1
    simp only [_root_.map_mul, sX, a_mul, a_sub, Pi.sub_apply, a_four, a_X, lap, flipA]
    ring

theorem deep_regular [Fact p.Prime] (hf : Period m f) (hm : 0 < m)
    (hg : ∀ i j, Regular p (force f i j)) (hc : p.Coprime m) :
    ∃ E : ℤ[X], (∀ i j, Regular p (act m E (p • f) i j)) ∧
      ∀ (K : Type) [Field K] [IsAlgClosed K] [CharP K p] (z : K), substZ z E = 0 →
         substZ z (digit p) = 0 := by
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.totient_pos.mpr hm).ne'
  have r := Nat.ModEq.pow_totient hc
  rw [hk] at r
  obtain ⟨v, hv⟩ := digit_iter (p := p) (X : ℤ[X]) k
  refine ⟨substZ (orbit p X k) (digit p) + (p : ℤ[X]) * v, ?_, ?_⟩
  · intro i j
    have d := lap_f hf hm hg
    have w := alt_axis d (orbit p X (k + 1)) i j
    rw [orbit_map, sX, a_return (flip_period hf) hm r] at w
    have e (g : ℤ[X]) : act m g (p • f) = act m (p * g) f := by
      rw [mul_comm, a_mul]
      have x : act m p f = p • f := by ext i j; simp [a_nat, nsmul_eq_mul]
      rw [x]
    rw [e, ← hv, a_sub, a_add, a_return hf hm r]
    convert w.sub (d i j) using 1
    simp only [lap, Pi.add_apply, Pi.sub_apply, a_X, a_four, flipA]; ring
  · intro K _ _ _ z h
    rw [_root_.map_add, subst_map, orbit_map, sX, _root_.map_mul, _root_.map_natCast,
      CharP.cast_eq_zero, zero_mul, add_zero] at h
    exact orbit_zero z k _ h

end Fault.Lattice.Deep

/- Every Fourier mode of a nonintegrality witness for p times the array is a root of the carry polynomial. -/
namespace Fault.Lattice.Deep
open Arithmetic Arithmetic.Q2 Polynomial Finset

variable {I K : Type} [Fintype I] [Field K] {p m : ℕ}
  {a : I → ℝ} {b : I → K} {x y : K} {v : Tile K} {f : Tile ℝ}

theorem twin_act (h : ∀ i j, Twin a b (f i j) (v i j)) (m : ℕ) (g : ℤ[X]) (i j : ℕ) :
    Twin a b (act m g f i j) (act m g v i j) := by
  induction g using poly_ind generalizing i j with
  | c r =>
    rw [a_c, a_c]
    obtain ⟨t, ht, ht'⟩ := h i j
    rw [← ht, ← ht']
    exact ⟨fun i => r * t i, by simp [form, mul_assoc, mul_sum], by simp [form, mul_assoc, mul_sum]⟩
  | h g r s t =>
    simp only [a_add, Pi.add_apply]
    exact (s _ _).add (t _ _)
  | s g e =>
    simp only [a_mul, a_X]
    exact (e _ _).add (e _ _)

theorem listen_step (hm : 0 < m) (hx : x^m = 1) (t : Period m v) (i j : ℕ) (y : K) :
    listen m x y (act m X v) i j = tr x * listen m x y v i j := by
  have e : listen m x y (act m X v) i j =
      listen m x y v (i + 1) j + listen m x y v (i + (m - 1)) j := by
    simp only [listen, tune, a_X, Nat.add_right_comm i _ 1, Nat.add_right_comm i _ (m - 1),
      mul_add, sum_add_distrib]
  have w := listen_x hm hx t (i + (m - 1)) j y
  rw [show i + (m - 1) + 1 = i + m by omega] at w
  have r : listen m x y v (i + m) j = listen m x y v i j := by
    simp only [listen, tune, Nat.add_right_comm i m, t.1]
  rw [r] at w
  rw [e, listen_x hm hx t, tr, add_mul]
  congr 1
  rw [w, inv_mul_cancel_left₀ (power_unit hm hx)]

theorem listen_act (hm : 0 < m) (hx : x^m = 1) (t : Period m v) (i j : ℕ) (y : K)
    (g : ℤ[X]) :
    listen m x y (act m g v) i j = substZ (tr x) g * listen m x y v i j := by
  induction g using poly_ind with
  | c a =>
    simp only [listen, tune, a_c, sC, mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    refine Finset.sum_congr rfl fun s _ => ?_
    ring
  | h g r u w =>
    rw [_root_.map_add, add_mul, ← u, ← w]
    simp only [listen, tune, a_add, Pi.add_apply, mul_add, sum_add_distrib]
  | s g u => rw [a_mul, listen_step hm hx (a_period t g), u, _root_.map_mul, sX, mul_assoc]

theorem detect [IsAlgClosed K] [CharP K p] [Fact p.Prime] (hm : 0 < m) (hc : p.Coprime m)
    (hf : Period m f) (hg : ∀ i j, Regular p (force f i j))
    (t : Period m v) (z : Null p a b) (h : ∀ i j, Twin a b ((p : ℝ) * f i j) (v i j))
    (hx : x^m = 1) {i j : ℕ} (e : listen m x y v i j ≠ 0) :
    substZ (tr x) (digit p) = 0 := by
  obtain ⟨g, r, s⟩ := deep_regular hf hm hg hc
  have q (i j) : Twin a b ((p • f) i j) (v i j) := by simpa [nsmul_eq_mul] using h i j
  have w (i j) := (twin_act q m g i j).vanish z (r i j)
  have d := listen_zero _ w m x y i j
  rw [listen_act hm hx t] at d
  exact s K _ ((mul_eq_zero.mp d).resolve_right e)

end Fault.Lattice.Deep

/- Projection onto the base detects every pole of order at least two. No reflection assumption is needed. -/
namespace Fault.Lattice.Deep
open Arithmetic Arithmetic.Q2 Polynomial Finset

variable {K : Type} [Field K] {p m u D : ℕ} {f : Tile ℝ} {r : K}

theorem flip_listen (m : ℕ) (x y : K) (v : Tile K) (i j : ℕ) :
    listen m y x (flipA v) j i = listen m x y v i j := by
  simp only [listen, tune, flipA, mul_sum]
  rw [sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  ring

theorem flip_force (f : Tile ℝ) (i j : ℕ) : force (flipA f) i j = force f j i := by
  simp only [force, flipA]; ring

end Fault.Lattice.Deep
