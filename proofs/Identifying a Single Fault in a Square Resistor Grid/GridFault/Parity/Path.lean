import GridFault.Parity.Residues
import Mathlib.Algebra.Polynomial.HasseDeriv
import Mathlib.Algebra.Polynomial.Taylor

/-!
# Centred path polynomials and their differential equation
-/

noncomputable section

/- A commutative algebra containing the path operator, the scalar operators,
   and all inverses of its invertible elements. -/
namespace Fault.Arithmetic.Q2

variable {m : ℕ}

def center (K : Op m) : Subalgebra ℝ (Op m) where
  carrier := {A | ∀ B : Op m, Commute B K → Commute A B}
  algebraMap_mem' r B _ := Algebra.commutes r B
  add_mem' ha hb B q := (ha B q).add_left (hb B q)
  mul_mem' ha hb B q := (ha B q).mul_left (hb B q)
  zero_mem' B _ := Commute.zero_left B
  one_mem' B _ := Commute.one_left B

abbrev Cen (K : Op m) := ↥(center K)

instance centerComm (K : Op m) : CommRing (Cen K) :=
  { (inferInstance : Ring (Cen K)) with
    mul_comm := fun a b => Subtype.ext (a.property b.val (b.property K (.refl K))) }

def base (K : Op m) : Cen K := ⟨K, fun _ h => h.symm⟩
def castR {K : Op m} (x : ℝ) : Cen K := algebraMap ℝ _ x

variable {K : Op m} {A B : Cen K} {a : ℝ}
def RC (A : Cen K) := RO A.val
def IU (A : Cen K) := ∃ B : Cen K, RC B ∧ A * B = 1

theorem RC.one : RC (1 : Cen K) := RO.one

theorem RC.zero : RC (0 : Cen K) := RO.zero

theorem RC.nat (i : ℕ) : RC (i : Cen K) := by
  induction i with
  | zero => simpa using (RC.zero : RC (0 : Cen K))
  | succ i ih =>
    rw [Nat.cast_succ]
    exact RO.add ih RO.one

theorem RC.add (h : RC A) (k : RC B) : RC (A + B) := RO.add h k

theorem RC.sub (h : RC A) (k : RC B) : RC (A - B) := RO.sub h k

theorem RC.mul (h : RC A) (k : RC B) : RC (A * B) := RO.mul h k

theorem RC.neg (h : RC A) : RC (-A) := RO.neg h

theorem RC.pow (h : RC A) (n : ℕ) : RC (A^n) := RO.pow h n

theorem RC.scale (ha : Regular 2 a) (h : RC A) : RC (a • A) := RO.scale ha h

theorem RC.real (ha : Regular 2 a) : RC (castR (K := K) a) := by
  unfold castR
  rw [Algebra.algebraMap_eq_smul_one]
  exact RC.one.scale ha

theorem RC.unit (h : RC A) : IU (1 + 2 * A) := by
  obtain ⟨B, hB, p, q⟩ := RO.exists_inverse h
  have eq : (1 + 2 * A).val = bump A.val := by
    change (1 : Op m) + (↑(2 : Cen K) : Op m) * A.val = _
    have f : (2 : Cen K) = (2 : ℝ) • (1 : Cen K) := by
      rw [← Algebra.algebraMap_eq_smul_one, map_ofNat]
    rw [f]
    change (1 : Op m) + ((2 : ℝ) • (1 : Op m)) * A.val = _
    rw [smul_mul_assoc, one_mul]
    rfl
  have mem : B ∈ center K := by
    intro X x
    have e : bump A.val * X = X * bump A.val := by
      rw [← eq]; exact (1 + 2 * A).property X x
    change B * X = X * B
    calc
      _ = B * X * (bump A.val * B) := by rw [p, mul_one]
      _ = B * (X * bump A.val) * B := by simp only [mul_assoc]
      _ = X * B := by rw [← e, ← mul_assoc, q, one_mul]
  refine ⟨⟨B, mem⟩, hB, Subtype.ext ?_⟩
  change (1 + 2 * A).val * B = 1
  rw [eq, p]

theorem RC.nil_unit {T D : Cen K} (h : RC A) (ht : RC T) (hd : RC D)
    (e : T^2 = 2 * D) : IU (1 + T * A) := by
  obtain ⟨B, b, f⟩ := (hd.mul (h.pow 2)).neg.unit
  refine ⟨(1 - T * A) * B, (RC.one.sub (ht.mul h)).mul b, ?_⟩
  rw [← mul_assoc, show (1 + T * A) * (1 - T * A) = 1 + 2*-(D * A^2) by
    rw [show (1 + T * A) * (1 - T * A) = 1 - T^2 * A^2 by ring, e]; ring, f]

end Fault.Arithmetic.Q2

/- Integer Chebyshev polynomials in trace normalization, evaluated in any
   commutative ring. -/
namespace Fault.Arithmetic.Q2

variable {R S : Type*} [CommRing R] [CommRing S]

def P (x : R) : ℕ → R
| 0 => 0
| 1 => 1
| n + 2 => x * P x (n + 1) - P x n

def Q (x : R) : ℕ → R
| 0 => 2
| 1 => x
| n + 2 => x * Q x (n + 1) - Q x n

@[simp] theorem P0 (x : R) : P x 0 = 0 := rfl
@[simp] theorem P1 (x : R) : P x 1 = 1 := rfl
@[simp] theorem Q0 (x : R) : Q x 0 = 2 := rfl
@[simp] theorem Q1 (x : R) : Q x 1 = x := rfl

theorem P2 (x : R) (n : ℕ) : P x (n + 2) = x * P x (n + 1) - P x n := by rw [P]

theorem Q2step (x : R) (n : ℕ) : Q x (n + 2) = x * Q x (n + 1) - Q x n := by rw [Q]

theorem twoStep {p : ℕ → Prop} (z : p 0) (s : p 1)
    (h : ∀ i, p i → p (i + 1) → p (i + 2)) (n : ℕ) : p n :=
  (show p n ∧ p (n + 1) by
    induction n with
    | zero => exact ⟨z, s⟩
    | succ i ih => exact ⟨ih.2, h i ih.1 ih.2⟩).1

theorem mapP (φ : R →+* S) (x : R) (n : ℕ) : φ (P x n) = P (φ x) n := by
  induction n using twoStep with
  | z => simp
  | s => simp
  | h n a b => rw [P2, map_sub, map_mul, b, a, P2]

theorem mapQ (φ : R →+* S) (x : R) (n : ℕ) : φ (Q x n) = Q (φ x) n := by
  induction n using twoStep with
  | z => simp [map_ofNat]
  | s => simp
  | h n a b => rw [Q2step, map_sub, map_mul, b, a, Q2step]

theorem Pneg (x : R) (n : ℕ) : P (-x) n = -(-1)^n * P x n := by
  induction n using twoStep with
  | z => simp
  | s => simp
  | h n a b => rw [P2, b, a, P2, pow_succ, pow_succ]; ring

theorem Qneg (x : R) (n : ℕ) : Q (-x) n = (-1)^n * Q x n := by
  induction n using twoStep with
  | z => simp
  | s => simp
  | h n a b => rw [Q2step, b, a, Q2step, pow_succ, pow_succ]; ring

theorem Pdouble (x : R) (n : ℕ) : P x (2 * n) = x * P (x^2 - 2) n := by
  induction n using twoStep with
  | z => simp
  | s => rw [show 2 * 1 = 0 + 2 by rfl, P2]; simp
  | h n a b =>
    have e : P x (2 * (n + 2)) = (x^2 - 2) * P x (2 * (n + 1)) - P x (2 * n) := by
      rw [show 2 * (n + 2) = 2 * n + 2 + 2 by omega, show 2 * (n + 1) = 2 * n + 2 by omega]
      rw [P2, P2 x (2 * n + 1), P2 x (2 * n)]; ring
    rw [e, b, a, P2]; ring

theorem Qdouble (x : R) (n : ℕ) : Q x (2 * n) = Q (x^2 - 2) n := by
  induction n using twoStep with
  | z => simp
  | s => rw [show 2 * 1 = 0 + 2 by rfl, Q2step]; simp [pow_two]
  | h n a b =>
    have e : Q x (2 * (n + 2)) = (x^2 - 2) * Q x (2 * (n + 1)) - Q x (2 * n) := by
      rw [show 2 * (n + 2) = 2 * n + 2 + 2 by omega, show 2 * (n + 1) = 2 * n + 2 by omega]
      rw [Q2step, Q2step x (2 * n + 1), Q2step x (2 * n)]; ring
    rw [e, b, a, Q2step]

theorem q_from_p (x : R) (n : ℕ) : Q x n = 2 * P x (n + 1) - x * P x n := by
  induction n using twoStep with
  | z => simp
  | s => rw [P2 x 0]; simp; ring
  | h n a b =>
    rw [Q2step, a, b, show n + 2 + 1 = n + 1 + 2 by omega, P2 x (n + 1), P2 x n]; ring

theorem p_prev (x : R) (n : ℕ) : 2 * P x n = x * P x (n + 1) - Q x (n + 1) := by
  rw [q_from_p, P2]; ring

theorem q_prev (x : R) (n : ℕ) : 2 * Q x n = x * Q x (n + 1) - (x^2 - 4) * P x (n + 1) := by
  rw [q_from_p, q_from_p, P2]; ring

theorem pell (x : R) (n : ℕ) : Q x n ^2 - (x^2 - 4) * P x n ^2 = 4 := by
  induction n with
  | zero => simp; ring
  | succ n ih =>
    rw [q_from_p, P2]
    rw [q_from_p] at ih
    calc
      _ = (2 * P x (n + 1) - x * P x n)^2 - (x^2 - 4) * P x n ^2 := by ring
      _ = 4 := ih

theorem p_back (x : R) (i l : ℕ) :
    Q x i * P x (l + i) - Q x (l + i) * P x i = 2 * P x l := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [q_from_p, q_from_p, P2 x i, ← Nat.add_assoc, P2 x (l + i)]
    rw [q_from_p, q_from_p] at ih
    calc
      _ = (2 * P x (i + 1) - x * P x i) * P x (l + i) -
        (2 * P x (l + i + 1) - x * P x (l + i)) * P x i := by ring
      _ = 2 * P x l := ih

theorem q_back (x : R) (i l : ℕ) :
    Q x i * Q x (l + i) - (x^2 - 4) * P x i * P x (l + i) = 2 * Q x l := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [q_from_p, q_from_p, P2 x i, ← Nat.add_assoc, P2 x (l + i)]
    rw [q_from_p, q_from_p] at ih
    calc
      _ = (2 * P x (i + 1) - x * P x i) * (2 * P x (l + i + 1) - x * P x (l + i)) -
        (x^2 - 4) * P x i * P x (l + i) := by ring
      _ = 2 * Q x l := ih

end Fault.Arithmetic.Q2

/- The reflected paths and their cyclic first vector. -/
namespace Fault.Arithmetic.Q2

variable {m : ℕ} {σ : ℝ}

def left (j : Fin m) : Fin m := ⟨j.val - 1, by omega⟩

def path (m : ℕ) (σ : ℝ) : Op m where
  toFun v j := v (left j) + if h : j.val + 1 < m then v ⟨j.val + 1, h⟩ else σ * v j
  map_add' v w := by
    ext j
    simp only [Pi.add_apply]
    split <;> ring
  map_smul' a v := by
    ext j
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    split <;> ring

def pulse (m i : ℕ) : Vec m := fun j => if j.val = i then 1 else 0
def block (m i : ℕ) : Vec m := fun j => if j.val < i then 1 else 0

theorem pulse_reg (m i : ℕ) : RV (pulse m i) := by
  intro j; unfold pulse; split <;> [exact Regular.one _; exact Regular.zero _]

theorem path_reg (h : Regular 2 σ) : RO (path m σ) := by
  intro v hv j
  change Regular 2 (v (left j) + if h : j.val + 1 < m then v ⟨j.val + 1, h⟩ else σ * v j)
  apply (hv _).add
  split <;> [apply hv; exact h.mul (hv j)]

def act {K : Op m} (A : Cen K) (v : Vec m) := A.val v

section Action

variable {K : Op m} {A B : Cen K} {x : ℝ} {v w : Vec m}

@[simp] theorem act_zero : act (0 : Cen K) v = 0 := rfl
@[simp] theorem act_one : act (1 : Cen K) v = v := rfl
@[simp] theorem act_base : act (base K) v = K v := rfl
@[simp] theorem act_add : act (A + B) v = act A v + act B v := rfl
@[simp] theorem act_sub : act (A - B) v = act A v - act B v := rfl
@[simp] theorem act_neg : act (-A) v = -act A v := rfl
@[simp] theorem act_mul : act (A * B) v = act A (act B v) := rfl
@[simp] theorem act_real : act (castR x : Cen K) v = x • v :=
  Module.algebraMap_end_apply ℝ ℝ _ x v
@[simp] theorem act_scale : act (x • A) v = x • act A v := rfl
@[simp] theorem act_add_v : act A (v + w) = act A v + act A w := map_add _ _ _
@[simp] theorem act_sub_v : act A (v - w) = act A v - act A w := map_sub _ _ _
@[simp] theorem act_scale_v : act A (x • v) = x • act A v := map_smul _ _ _
@[simp] theorem act_two : act (2 : Cen K) v = (2 : ℝ) • v := by
  rw [show (2 : Cen K) = castR 2 by unfold castR; rw [map_ofNat], act_real]
@[simp] theorem act_four : act (4 : Cen K) v = (4 : ℝ) • v := by
  rw [show (4 : Cen K) = castR 4 by unfold castR; rw [map_ofNat], act_real]

theorem act_comm (A B : Cen K) (v : Vec m) :
    act A (act B v) = act B (act A v) := by rw [← act_mul, mul_comm, act_mul]

theorem RC.ap (h : RC A) (g : RV v) : RV (act A v) := h g

end Action

abbrev K (m : ℕ) (σ : ℝ) := base (path m σ)

theorem step_block (σ : ℝ) (i : ℕ) (h : i + 2 ≤ m) :
    path m σ (block m (i + 1)) - block m i = block m (i + 2) := by
  ext j
  change ((if j.val - 1 < i + 1 then (1 : ℝ) else 0) +
      (if e : j.val + 1 < m then (if j.val + 1 < i + 1 then 1 else 0) else σ * (block m (i + 1)) j)) -
      (block m i) j = (block m (i + 2)) j
  unfold block
  split_ifs <;> first | omega | norm_num

theorem P_head (σ : ℝ) (i : ℕ) (h : i ≤ m) :
    act (P (K m σ) i) (pulse m 0) = block m i := by
  induction i using twoStep with
  | z => ext j; simp [block]
  | s => ext j; simp [block, pulse, Nat.lt_one_iff]
  | h i a b =>
    rw [P2, act_sub, act_mul, a (by omega), b (by omega)]
    exact step_block σ i h

theorem block_diff (m i : ℕ) : block m (i + 1) - block m i = pulse m i := by
  ext j
  simp only [Pi.sub_apply, block, pulse]
  split_ifs <;> first | omega | norm_num

theorem pulse_as_P (σ : ℝ) (i : ℕ) (h : i < m) :
    act (P (K m σ) (i + 1) - P (K m σ) i) (pulse m 0) = pulse m i := by
  rw [act_sub, P_head σ _ h, P_head σ _ (by omega), block_diff]

theorem sum_pulse (v : Vec m) :
    ∑ j : Fin m, v j • pulse m j.val = v := by
  ext i
  rw [Finset.sum_apply]
  simp [pulse, ← Fin.ext_iff]

theorem from_head {A B : Cen (path m σ)}
    (h : act A (pulse m 0) = act B (pulse m 0)) : A = B := by
  apply Subtype.ext
  apply LinearMap.ext
  intro v
  rw [← sum_pulse v, map_sum, map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_smul, map_smul, ← pulse_as_P σ _ j.isLt]
  change v j • act A _ = v j • act B _
  rw [act_comm A, act_comm B, h]

theorem RC.of_head {A : Cen (path m σ)} (hs : Regular 2 σ)
    (h : RV (act A (pulse m 0))) : RC A := by
  have p : ∀ i, RC (P (K m σ) i) := by
    intro i
    induction i using twoStep with
    | z => exact RC.zero
    | s => exact RC.one
    | h i a b =>
      rw [P2]
      exact ((show RC (K m σ) from path_reg hs).mul b).sub a
  intro v hv
  rw [← sum_pulse v, map_sum]
  apply (show ∀ (f : Fin m → Vec m) (s : Finset (Fin m)), (∀ j ∈ s, RV (f j)) →
      RV (∑ j ∈ s, f j) from by
    intro f s t
    induction s using Finset.induction_on with
    | empty => rw [Finset.sum_empty]; exact RV.zero
    | @insert i s hi ih =>
      rw [Finset.sum_insert hi]
      exact (t i (by simp)).add (ih (fun j hj => t j (by simp [hj]))))
  intro j _
  rw [map_smul, ← pulse_as_P σ _ j.isLt]
  apply RV.scale (hv j)
  change RV (act A _)
  rw [act_comm A]
  exact ((p _).sub (p _)).ap h

end Fault.Arithmetic.Q2

namespace Fault.Arithmetic.Q2

variable {m i : ℕ} {σ : ℝ}

theorem last_block (m : ℕ) (σ : ℝ) :
    path m σ (block m m) - (2 : ℝ) • block m (m - 1) =
      (1 + σ) • pulse m (m - 1) := by
  ext j
  change ((if j.val - 1 < m then (1 : ℝ) else 0) +
    (if e : j.val + 1 < m then (if j.val + 1 < m then 1 else 0) else σ * (block m m) j)) -
    2 * (block m (m - 1)) j = (1 + σ) * pulse m (m - 1) j
  unfold block pulse
  split_ifs <;> first | omega | ring

theorem Q_last (σ : ℝ) (h : 1 ≤ m) :
    act (Q (K m σ) m) (pulse m 0) = (1 + σ) • pulse m (m - 1) := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show m ≠ 0 by omega)
  have he : Q (K (r + 1) σ) (r + 1) =
      K (r + 1) σ * P (K (r + 1) σ) (r + 1) - 2 * P (K (r + 1) σ) r :=
    by rw [p_prev]; ring
  rw [he, act_sub, act_mul, act_mul, act_two, P_head σ _ (by omega),
    P_head σ _ (by omega)]
  exact last_block (r + 1) σ

theorem Q_head (σ : ℝ) (hi : 1 ≤ i) (h : i < m) :
    act (Q (K m σ) i) (pulse m 0) = pulse m (i - 1) + pulse m i := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show i ≠ 0 by omega)
  have he : Q (K m σ) (r + 1) = P (K m σ) (r + 2) - P (K m σ) r := by
    rw [q_from_p, P2]; ring
  rw [he, act_sub, P_head σ _ (by omega), P_head σ _ (by omega)]
  change block m (r + 2) - block m r = pulse m r + pulse m (r + 1)
  rw [← block_diff m r, ← block_diff m (r + 1)]
  ext j
  simp only [Pi.sub_apply, Pi.add_apply]
  ring

theorem delta_head (σ : ℝ) (hi : 1 ≤ i) (h : i < m) :
    act ((2 - K m σ) * P (K m σ) i) (pulse m 0) = pulse m (i - 1) - pulse m i := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show i ≠ 0 by omega)
  have he : (2 - K m σ) * P (K m σ) (r + 1) =
      (P (K m σ) (r + 1) - P (K m σ) r) -
      (P (K m σ) (r + 2) - P (K m σ) (r + 1)) := by
    rw [P2]; ring
  rw [he, act_sub, pulse_as_P σ _ (by omega), pulse_as_P σ _ (by omega)]
  rfl

abbrev Km (m : ℕ) := K m (-1)
abbrev Kp (m : ℕ) := K m 1

theorem Km_reg (m : ℕ) : RC (Km m) := path_reg (Regular.one _).neg

theorem Kp_reg (m : ℕ) : RC (Kp m) := path_reg (Regular.one _)

theorem Km_zero (h : 1 ≤ m) : Q (Km m) m = 0 := by
  apply from_head
  rw [Q_last _ h, act_zero]
  simp

theorem Km_inv (h : 1 ≤ m) : Q (Km m) (m - 1) * P (Km m) m = 2 := by
  have b := p_back (Km m) (m - 1) 1
  rw [show 1 + (m - 1) = m by omega, Km_zero h, zero_mul, sub_zero, P1, mul_one] at b
  exact b

theorem Kp_zero (h : 1 ≤ m) : ((Kp m)^2 - 4) * P (Kp m) m = 0 := by
  apply from_head
  have b : path m 1 (block m m) = (2 : ℝ) • block m m := by
    ext j
    change ((if j.val - 1 < m then (1 : ℝ) else 0) +
      (if e : j.val + 1 < m then (if j.val + 1 < m then 1 else 0) else 1 * (block m m) j)) =
      2 * (block m m) j
    unfold block
    split_ifs <;> first | omega | ring
  rw [act_mul, P_head 1 m le_rfl, act_sub, pow_two, act_mul, act_four, act_zero]
  change path m 1 (path m 1 (block m m)) - (4 : ℝ) • block m m = 0
  rw [b, map_smul, b, smul_smul]
  norm_num

theorem Kp_square (h : 1 ≤ m) : Q (Kp m) m ^2 = 4 := by
  have b := pell (Kp m) m
  rw [pow_two (P _ _), ← mul_assoc, Kp_zero h, zero_mul, sub_zero] at b
  exact b

theorem Kp_half_reg (h : 1 ≤ m) : RC (((1 : ℝ) / 2) • Q (Kp m) m) := by
  apply RC.of_head (Regular.one _)
  rw [act_scale, Q_last _ h, smul_smul]
  norm_num
  exact pulse_reg _ _

end Fault.Arithmetic.Q2

/- Reflection and propagation of the actual Wire columns. -/
namespace Fault.Arithmetic.Q2

variable {m i : ℕ} {σ τ : ℝ} {F : Columns}

def col (m : ℕ) (F : Columns) (i : ℕ) : Vec m := fun j => F i j.val
abbrev A (m : ℕ) (σ : ℝ) := 4 - K m σ

theorem wire_start (w : Wire m τ σ F) :
    (2 : ℝ) • col m F 0 = pulse m 0 := by
  ext j
  change 2 * F 0 j.val = _
  rw [w.start _ j.isLt]
  unfold pulse; split <;> norm_num

theorem wire_step (w : Wire m τ σ F) (hi : 1 ≤ i) (h : i < m) :
    act (A m σ) (col m F i) = col m F (i + 1) + col m F (i - 1) := by
  ext j
  rw [act_sub, act_four, act_base]
  change 4 * F i j.val - (F i (j.val - 1) +
    (if j.val + 1 < m then F i (j.val + 1) else σ * F i j.val)) =
    F (i + 1) j.val + F (i - 1) j.val
  linarith [w.step i hi h _ j.isLt]

theorem wire_last (w : Wire m 1 σ F) :
    act (A m σ) (col m F m) = (2 : ℝ) • col m F (m - 1) := by
  ext j
  rw [act_sub, act_four, act_base]
  change 4 * F m j.val - (F m (j.val - 1) +
    (if j.val + 1 < m then F m (j.val + 1) else σ * F m j.val)) = 2 * F (m - 1) j.val
  linarith [w.last rfl _ j.isLt]

theorem wire_q (w : Wire m 1 σ F) (l : ℕ) (hl : l ≤ m) :
    act (Q (A m σ) l) (col m F m) = (2 : ℝ) • col m F (m - l) := by
  induction l using twoStep with
  | z => simp
  | s => exact wire_last w
  | h l b c =>
    rw [Q2step, act_sub, act_mul, c (by omega), b (by omega), act_scale_v,
      wire_step w (i := m - (l + 1)) (by omega) (by omega),
      show m - (l + 1) + 1 = m - l by omega, show m - (l + 1) - 1 = m - (l + 2) by omega, smul_add]
    exact add_sub_cancel_left _ _

theorem wire_p (w : Wire m (-1) σ F) (l : ℕ) (hl : l ≤ m) :
    act (P (A m σ) l) (col m F (m - 1)) = col m F (m - l) := by
  induction l using twoStep with
  | z =>
    rw [P0, act_zero, Nat.sub_zero]
    exact funext fun j => (w.zero rfl _ j.isLt).symm
  | s => simp
  | h l b c =>
    rw [P2, act_sub, act_mul, c (by omega), b (by omega),
      wire_step w (i := m - (l + 1)) (by omega) (by omega),
      show m - (l + 1) + 1 = m - l by omega, show m - (l + 1) - 1 = m - (l + 2) by omega]
    exact add_sub_cancel_left _ _

theorem wireQ (w : Wire m 1 σ F) (h : i ≤ m) :
    (2 : ℝ) • act (Q (A m σ) m) (col m F i) =
      act (Q (A m σ) (m - i)) (pulse m 0) := by
  have b : act (Q (A m σ) m) (col m F m) = pulse m 0 := by
    rw [wire_q w _ le_rfl, Nat.sub_self, wire_start w]
  rw [← b, act_comm, wire_q w _ (by omega), Nat.sub_sub_self h, act_scale_v]

theorem wireP (w : Wire m (-1) σ F) (h : i ≤ m) :
    (2 : ℝ) • act (P (A m σ) m) (col m F i) =
      act (P (A m σ) (m - i)) (pulse m 0) := by
  have b : (2 : ℝ) • act (P (A m σ) m) (col m F (m - 1)) = pulse m 0 := by
    rw [wire_p w _ le_rfl, Nat.sub_self, wire_start w]
  rw [← b, act_scale_v, act_comm (P _ (m - i)), wire_p w _ (by omega), Nat.sub_sub_self h]

end Fault.Arithmetic.Q2

/- Ordinary derivatives in the coefficient ring itself. -/
namespace Fault.Arithmetic.Q2
open Polynomial
variable {R : Type*} [CommRing R]

theorem diffQ (n : ℕ) : derivative (Q (X : R[X]) n) = (n : R[X]) * P X n := by
  induction n using twoStep with
  | z => simp
  | s => simp
  | h n a b =>
    rw [Q2step, derivative_sub, derivative_mul, derivative_X, b, a, q_from_p, P2]
    push_cast
    ring

theorem diffP (n : ℕ) : (X^2 - 4) * derivative (P (X : R[X]) n) = (n : R[X]) * Q X n - X * P X n := by
  induction n using twoStep with
  | z => simp
  | s => simp
  | h n a b =>
    rw [P2, derivative_sub, derivative_mul, derivative_X, mul_sub, mul_add,
      mul_left_comm _ X (derivative _), a, b, Q2step, q_from_p, q_from_p, P2]
    push_cast
    ring

def J (n r : ℕ) : R[X] := derivative^[r] (P X n)

@[simp] theorem J_zero (n : ℕ) : (J n 0 : R[X]) = P X n := rfl

theorem J_succ (n r : ℕ) : (J n (r + 1) : R[X]) = derivative (J n r) :=
  Function.iterate_succ_apply' _ _ _

theorem ode (n r : ℕ) :
    (X^2 - 4) * (J n (r + 2) : R[X]) =
      -(2 * (r : R[X]) + 3) * X * J n (r + 1) + ((n : R[X])^2 - ((r : R[X]) + 1)^2) * J n r := by
  induction r with
  | zero =>
    have a := congrArg (derivative (R := R)) (diffP n)
    simp only [derivative_mul, derivative_sub, derivative_natCast, derivative_ofNat,
      derivative_X, diffQ, derivative_pow] at a
    norm_num [map_ofNat] at a
    rw [J_succ, J_succ, J_zero]
    push_cast
    calc
      _ = 2 * X * derivative (P (X : R[X]) n) + (X^2 - 4) * derivative (derivative (P (X : R[X]) n))-
          2 * X * derivative (P (X : R[X]) n) := by ring
      _ = _ := by rw [a]; ring
  | succ r ih =>
    have a := congrArg (derivative (R := R)) ih
    simp only [derivative_mul, derivative_sub, derivative_add, derivative_natCast,
      derivative_ofNat, derivative_X, derivative_neg, derivative_one,
      derivative_pow, ← J_succ] at a
    norm_num [map_ofNat] at a
    push_cast
    calc
      _ = 2 * X * J n (r + 2) + (X^2 - 4) * J n (r + 2 + 1) - 2 * X * J n (r + 2) := by ring
      _ = _ := by rw [a]; ring

theorem degreeP (n : ℕ) : (P (X : R[X]) (n + 1)).natDegree ≤ n := by
  induction n using twoStep with
  | z => simp
  | s => rw [P2 X 0]; simpa using natDegree_X_le (R := R)
  | h n a b =>
    rw [show n + 2 + 1 = n + 1 + 2 by omega, P2 X (n + 1)]
    apply (natDegree_sub_le _ _).trans
    apply max_le _ (by omega)
    apply natDegree_mul_le.trans
    have x := natDegree_X_le (R := R)
    omega

theorem degreeQ (n : ℕ) : (Q (X : R[X]) n).natDegree ≤ n := by
  induction n using twoStep with
  | z => simp
  | s => exact natDegree_X_le
  | h n a b =>
    rw [Q2step]
    apply (natDegree_sub_le _ _).trans
    apply max_le _ (by omega)
    apply natDegree_mul_le.trans
    have x := natDegree_X_le (R := R)
    omega

theorem evalP (x : R) (n : ℕ) : eval x (P X n) = P x n := by
  have e := mapP (evalRingHom x) X n
  change eval x (P X n) = P (eval x X) n at e
  simpa using e

theorem evalQ (x : R) (n : ℕ) : eval x (Q X n) = Q x n := by
  have e := mapQ (evalRingHom x) X n
  change eval x (Q X n) = Q (eval x X) n at e
  simpa using e

def jval (x : R) (n r : ℕ) : R := eval x (J n r)

@[simp] theorem jval_zero (x : R) (n : ℕ) : jval x n 0 = P x n := by
  simp [jval, evalP]

theorem jval_one (x : R) (n : ℕ) :
    (x^2 - 4) * jval x n 1 = (n : R) * Q x n - x * P x n := by
  have e := congrArg (eval x) (diffP n)
  simpa only [jval, J_succ, J_zero, eval_sub, eval_mul, eval_pow, eval_ofNat,
    eval_natCast, eval_X, evalP, evalQ] using e

theorem jval_ode (x : R) (n r : ℕ) :
    (x^2 - 4) * jval x n (r + 2) =
      -(2 * (r : R) + 3) * x * jval x n (r + 1) + ((n : R)^2 - ((r : R) + 1)^2) * jval x n r := by
  have e := congrArg (eval x) (ode n r)
  simpa only [jval, eval_sub, eval_mul, eval_pow, eval_ofNat, eval_neg, eval_add,
    eval_natCast, eval_X, eval_one] using e

theorem dQ (n r : ℕ) : derivative^[r + 1] (Q (X : R[X]) n) = n • J n r := by
  rw [Function.iterate_succ_apply, diffQ, ← nsmul_eq_mul, iterate_derivative_smul]
  rfl

variable [Algebra ℝ R]

def facI (R : Type*) [CommRing R] [Algebra ℝ R] (r : ℕ) : R :=
  algebraMap ℝ R (r.factorial : ℝ)⁻¹

theorem facI_eq (r : ℕ) : facI R r * (r.factorial : R) = 1 := by
  have e : (r.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)
  unfold facI
  rw [← map_natCast (algebraMap ℝ R), ← map_mul, inv_mul_cancel₀ e, map_one]

theorem shift (x y : R) {p : R[X]} {n : ℕ} (h : p.natDegree < n) :
    eval (x + y) p = ∑ r ∈ Finset.range n,
      facI R r * eval x (derivative^[r] p) * y^r := by
  rw [add_comm, ← taylor_eval, eval_eq_sum_range' (show (taylor x p).natDegree < n by
    rw [natDegree_taylor]; exact h)]
  apply Finset.sum_congr rfl
  intro r _
  rw [taylor_coeff, ← factorial_smul_hasseDeriv, LinearMap.smul_apply, eval_smul,
    nsmul_eq_mul, ← mul_assoc, facI_eq, one_mul]

theorem shiftP (x y : R) (n : ℕ) :
    P (x + y) n = ∑ r ∈ Finset.range n, facI R r * jval x n r * y^r := by
  cases n with
  | zero => simp
  | succ n =>
    rw [← evalP, shift x y (Nat.lt_succ_of_le (degreeP n))]
    rfl

theorem shiftQ (x y : R) (n : ℕ) :
    Q (x + y) n = Q x n + (n : R) * y*
      ∑ r ∈ Finset.range n, facI R (r + 1) * jval x n r * y^r := by
  rw [← evalQ, shift x y (Nat.lt_succ_of_le (degreeQ n)), Finset.sum_range_succ', add_comm]
  congr 1
  · simp [facI, evalQ]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro r _
  rw [dQ, eval_smul, nsmul_eq_mul, pow_succ]
  unfold jval
  ring

end Fault.Arithmetic.Q2

/- Factorial-denominator bounds in the localization at two. -/
namespace Fault.Arithmetic.Q2
open Nat

theorem strip_factorial (n : ℕ) :
    ∃ b : ℕ, b % 2 = 1 ∧ factorial (2 * n) = 2^n * factorial n * b := by
  induction n with
  | zero => exact ⟨1, by decide, by decide⟩
  | succ n ih =>
    obtain ⟨b, h, e⟩ := ih
    refine ⟨(2 * n + 1) * b, ?_, ?_⟩
    · rw [Nat.mul_mod, h]; omega
    rw [show 2 * n.succ = 2 * n + 1 + 1 by omega, factorial_succ, factorial_succ (2 * n), e,
      factorial_succ n, pow_succ]
    ring

theorem regular2 : Regular 2 (2 : ℝ) := by simpa using Regular.nat 2 2

theorem half_factorial (n : ℕ) (hn : 0 < n) :
    Regular 2 ((2 : ℝ)^(n - 1) / (factorial n : ℝ)) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases Nat.even_or_odd n with ⟨k, hk⟩ | ⟨k, hk⟩
    · rw [← two_mul] at hk
      subst n
      obtain ⟨b, h, e⟩ := strip_factorial k
      have q := (ih k (by omega) (by omega)).div_odd (r := (b : ℤ)) (by omega)
      rw [e, show 2 * k - 1 = k + (k - 1) by omega, pow_add]
      rw [Int.cast_natCast] at q
      push_cast
      rw [div_mul_eq_div_div, mul_div_mul_left _ _ (by positivity)]
      exact q
    · subst n
      rcases Nat.eq_zero_or_pos k with h|h
      · subst k; simpa using Regular.one 2
      have q := (regular2.mul (ih (2 * k) (by omega) (by omega))).div_odd
        (r := ((2 * k + 1 : ℕ) : ℤ)) (by omega)
      rw [factorial_succ, show 2 * k + 1 - 1 = 2 * k - 1 + 1 by omega, _root_.pow_succ']
      rw [Int.cast_natCast, ← mul_div_assoc] at q
      rw [Nat.cast_mul, mul_comm ((2 * k + 1 : ℕ) : ℝ), div_mul_eq_div_div]
      exact q

def β (r : ℕ) : ℝ := (2 : ℝ)^r / (r.factorial : ℝ)
def γ (r : ℕ) : ℝ := (2 : ℝ)^r / ((r + 1).factorial : ℝ)

theorem γ_reg (r : ℕ) : Regular 2 (γ r) := half_factorial (r + 1) (by omega)

theorem β_reg (r : ℕ) : Regular 2 (β r) := by
  have h := (Regular.nat 2 (r + 1)).mul (γ_reg r)
  unfold γ at h
  rw [factorial_succ, Nat.cast_mul, ← mul_div_assoc, mul_div_mul_left _ _ (by positivity)] at h
  exact h

def coeffProd (k : ℕ) : ℕ → ℝ
| 0 => 1
| r + 1 => ((k : ℝ)^2 - ((r : ℝ) + 1)^2) * coeffProd k r

def α (k r : ℕ) : ℝ := γ (2 * r) * coeffProd k r

theorem α_zero (k : ℕ) : α k 0 = 1 := by norm_num [α, γ, coeffProd]

theorem α_one (k : ℕ) : α k 1 = 2 * ((k : ℝ)^2 - 1) / 3 := by
  norm_num [α, γ, coeffProd, Nat.factorial]; ring

theorem α_two (k : ℕ) : α k 2 = 2 * ((k : ℝ)^2 - 1) * ((k : ℝ)^2 - 4) / 15 := by
  norm_num [α, γ, coeffProd, Nat.factorial]; ring

end Fault.Arithmetic.Q2
