import GridFault.Parity.Rows

/-!
# Lifted wire weights and derivative evaluations
-/

noncomputable section

/- Exact solution of the reflected wire when a transfer denominator
   admits a scalar multiple of an inverse. -/
namespace Fault.Arithmetic.Q2

variable {m i : ℕ} {L : Op m} {σ : ℝ} {F : Columns} {x y : Cen L}

def Canc (x : Cen L) := ∀ {u v : Vec m}, act x u = act x v → u = v

theorem canc_scalar {a : ℝ} (ha : a ≠ 0) (h : y * x = castR a) : Canc x := by
  intro u v e
  have b := congrArg (act y) e
  rw [← act_mul, ← act_mul, h, act_real, act_real] at b
  ext j
  exact mul_left_cancel₀ ha (congrFun b j)

theorem act_num (n : ℕ) [n.AtLeastTwo] (u : Vec m) :
    act (OfNat.ofNat n : Cen L) u = (OfNat.ofNat n : ℝ) • u := by
  rw [← map_ofNat (algebraMap ℝ (Cen L)) n]
  exact act_real

theorem act_nat (n : ℕ) (u : Vec m) :
    act (n : Cen L) u = (n : ℝ) • u := by
  rw [← map_natCast (algebraMap ℝ (Cen L)) n]
  exact act_real

theorem act_cast_mul (a : ℝ) (u : Vec m) :
    act (castR a * x) u = a • act x u := by rw [act_mul, act_real]

theorem solveP (w : Wire m (-1) σ F) (hi : i ≤ m) (z : Cen (path m σ))
    (c : Canc (P (A m σ) m)) (e : P (A m σ) m * z = Q (A m σ) m) :
    (4 : ℝ) • col m F i = act (Q (A m σ) i - P (A m σ) i * z) (pulse m 0) := by
  apply c
  rw [← act_mul, act_scale_v]
  have d : P (A m σ) m * (Q (A m σ) i - P (A m σ) i * z) = 2 * P (A m σ) (m - i) := by
    have p := p_back (A m σ) i (m - i)
    rw [Nat.sub_add_cancel hi, ← e] at p
    rw [← p]; ring
  rw [d, act_mul, act_two, ← wireP w hi, smul_smul]
  norm_num

theorem solveQ (w : Wire m 1 σ F) (hi : i ≤ m) (z : Cen (path m σ)) (a : ℝ)
    (c : Canc (Q (A m σ) m))
    (e : Q (A m σ) m * z = castR a * ((A m σ)^2 - 4) * P (A m σ) m) :
    (4 * a) • col m F i =
      act (castR a * Q (A m σ) i - P (A m σ) i * z) (pulse m 0) := by
  apply c
  rw [← act_mul, act_scale_v]
  have d : Q (A m σ) m * (castR a * Q (A m σ) i - P (A m σ) i * z) =
      castR a * (2 * Q (A m σ) (m - i)) := by
    have p := q_back (A m σ) i (m - i)
    rw [Nat.sub_add_cancel hi] at p
    rw [← p, mul_sub, show Q (A m σ) m * (P (A m σ) i * z) =
      P (A m σ) i * (Q (A m σ) m * z) by ring, e]; ring
  rw [d, act_cast_mul, act_mul, act_two, ← wireQ w hi, smul_smul, smul_smul]
  rw [show (4 : ℝ) * a = a * 2 * 2 by ring]

end Fault.Arithmetic.Q2

namespace Fault.Arithmetic.Q2
variable {m i : ℕ} {f : Frame m} {F : Columns}

theorem even_pow {R : Type*} [CommRing R] (h : 2 ∣ m) : (-1 : R)^m = 1 := by
  obtain ⟨u, rfl⟩ := h
  rw [pow_mul, neg_one_sq, one_pow]

namespace Frame
variable (f : Frame m)

theorem A_z : A m (-1) = 4 - 2 * (Frame.z (m := m)) := by rw [← xy]

theorem A_B : A m (-1) = -2 * Frame.z * B f.t := by
  rw [A_z, B]
  calc
    _ = 4 * (Frame.z * f.t) - 2 * Frame.z := by rw [f.zt, mul_one]
    _ = _ := by ring

theorem delta_A : (A m (-1))^2 - 4 = 4 * Frame.z^2 * C f.t := by
  rw [f.A_B, C]
  calc
    _ = (-2 * Frame.z * B f.t)^2 - 4 * (Frame.z * f.t)^2 := by rw [f.zt, one_pow, mul_one]
    _ = _ := by ring

theorem delta_K : (Km m)^2 - 4 = 4 * Frame.z^2 * W f.t := by
  rw [xy, W]
  calc
    _ = (2 * Frame.z)^2 - 4 * (Frame.z * f.t)^2 := by rw [f.zt, one_pow, mul_one]
    _ = _ := by ring

theorem pa (hm : 16 ∣ m) (hp : 13 ≤ m) :
    P (A m (-1)) m = -(P (Km m) m) * f.d := by
  rw [show A m (-1) = -(Km m - 4) by unfold A; ring, Pneg, even_pow (by omega),
    f.P_shift (by omega)]
  ring

theorem qa (hm : 16 ∣ m) (hp : 13 ≤ m) :
    Q (A m (-1)) m = -4 * (m : M m) * P (Km m) m * f.e := by
  rw [show A m (-1) = -(Km m - 4) by unfold A; ring, Qneg, even_pow (by omega),
    f.Q_shift (by omega), one_mul]

end Frame
namespace Tr
variable (q : Tr f)
include q

theorem cancP (hm : 16 ∣ m) (hp : 13 ≤ m) : Canc (P (A m (-1)) m) := by
  apply canc_scalar (y := Q (Km m) (m - 1) * q.di) (a := -2) (by norm_num)
  rw [f.pa hm hp]
  calc
    _ = -(Q (Km m) (m - 1) * P (Km m) m) * (f.d * q.di) := by ring
    _ = _ := by rw [Km_inv (by omega), q.dd, mul_one, castR, map_neg, map_ofNat]

theorem cancQ (hm : 16 ∣ m) (hp : 13 ≤ m) : Canc (Q (A m (-1)) m) := by
  apply canc_scalar (y := Q (Km m) (m - 1) * q.ei) (a := -8 * (m : ℝ)) (by
    have : 0 < m := by omega
    exact mul_ne_zero (by norm_num) (by positivity))
  rw [f.qa hm hp]
  calc
    _ = -4 * (m : M m) * (Q (Km m) (m - 1) * P (Km m) m) * (f.e * q.ei) := by ring
    _ = _ := by
      rw [Km_inv (by omega), q.ee, mul_one, castR, map_mul, map_neg, map_ofNat, map_natCast]
      ring

theorem wireV (hm : 16 ∣ m) (hp : 13 ≤ m) (w : Wire m (-1) (-1) F) (hi : i ≤ m) :
    (4 : ℝ) • col m F i =
      act (Q (A m (-1)) i - P (A m (-1)) i * (4 * (m : M m) * q.V)) (pulse m 0) := by
  apply solveP w hi _ (q.cancP hm hp)
  rw [f.pa hm hp, f.qa hm hp, V]
  calc
    _ = -4 * (m : M m) * P (Km m) m * f.e * (f.d * q.di) := by ring
    _ = _ := by rw [q.dd, mul_one]

theorem wireG (hm : 16 ∣ m) (hp : 13 ≤ m) (w : Wire m 1 (-1) F) (hi : i ≤ m) :
    (4 * (m : ℝ)) • col m F i =
      act ((m : M m) * Q (A m (-1)) i + P (A m (-1)) i * (Frame.z^2 * q.L)) (pulse m 0) := by
  have e : Q (A m (-1)) m* -(Frame.z^2 * q.L) =
      castR (m : ℝ) * ((A m (-1))^2 - 4) * P (A m (-1)) m := by
    rw [f.pa hm hp, f.qa hm hp, L, f.delta_A, castR, map_natCast]
    calc
      _ = (m : M m) * (4 * Frame.z^2 * C f.t) * (-(P (Km m) m) * f.d) * (f.e * q.ei) := by ring
      _ = _ := by rw [q.ee, mul_one]
  have d := solveQ w hi _ _ (q.cancQ hm hp) e
  rw [castR, map_natCast, mul_neg, sub_neg_eq_add] at d
  exact d

end Tr
end Fault.Arithmetic.Q2

namespace Fault.Arithmetic.Q2

variable {m k : ℕ} {f : Frame m} {F : Columns}

theorem weight_apply (φ : M m →ₗ[ℝ] ℝ) (a y b : M m) (e : a^2 - 4 = 4 * y)
    (k : ℕ) (c : ℝ) (g : ℕ → M m) (p : ∀ r, a * y^r * b = sc c * g r) :
    φ (P a (2 * k) * b) = (k : ℝ) * c * weighted k (fun r => φ (g r)) := by
  rw [expand a y e, weighted, Finset.mul_sum, Finset.sum_mul, map_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro r _
  rw [show (k : M m) * a * (sc (α k r) * y^r) * b = sc (k : ℝ) * (sc (α k r) * (a * y^r * b)) by
    unfold sc; rw [map_natCast]; ring, p r, map_sc, map_sc, map_sc]
  ring

namespace Tr
variable (q : Tr f)

theorem weightV (j : Fin m) (k : ℕ) :
    sample j (P (A m (-1)) (2 * k) * (4 * (m : M m) * q.V)) =
      (k : ℝ) * (-8 * (m : ℝ)) * weighted k (q.vrow j) := by
  apply weight_apply _ _ (Frame.z^2 * C f.t) _ (by rw [f.delta_A, mul_assoc]) _ _
    (fun r => Frame.z^(2 * r + 1) * q.vt r)
  intro r
  rw [f.A_B, vt, sc, map_mul, map_neg, map_ofNat, map_natCast, mul_pow, ← pow_mul, pow_succ]
  ring

theorem weightG (j : Fin m) (k : ℕ) :
    sample j (P (A m (-1)) (2 * k) * (Frame.z^2 * q.L)) =
      (k : ℝ) * 2 * weighted k (q.grow j) := by
  apply weight_apply _ _ (Frame.z^2 * C f.t) _ (by rw [f.delta_A, mul_assoc]) _ _
    (fun r => Frame.z^(2 * r + 3) * q.gt r)
  intro r
  rw [f.A_B, gt, sc, map_ofNat, mul_pow, ← pow_mul, pow_add]
  ring

theorem weightH (hp : 13 ≤ m) (l k : ℕ) :
    theta hp (P (Km m) (2 * k) * ((2 - Km m) * f.t^2 * q.H * stack (A m (-1)) l)) =
      (k : ℝ) * (-4) * weighted k (q.hrow hp l) := by
  apply weight_apply _ _ (Frame.z^2 * W f.t) _ (by rw [f.delta_K, mul_assoc]) _ _
    (fun r => Frame.z^(2 * r) * q.ht r * stack (4 - 2 * Frame.z) l)
  intro r
  have x : Km m * (2 - Km m) * f.t^2 = -4 * (1 - f.t) := by
    calc
      _ = 2 * (Km m * f.t) * f.t - (Km m * f.t)^2 := by ring
      _ = _ := by rw [f.kt]; ring
  rw [ht, sc, map_neg, map_ofNat, mul_pow, ← pow_mul, Frame.A_z]
  calc
    _ = (Km m * (2 - Km m) * f.t^2) * (Frame.z^(2 * r) * W f.t^r * q.H * stack (4 - 2 * Frame.z) l) := by ring
    _ = _ := by rw [x]; ring

theorem lowerV (hm : 16 ∣ m) (hp : 13 ≤ m) (w : Wire m (-1) (-1) F)
    (hk : 1 ≤ k) (j : Fin m) (e : 2 * k + 2 ≤ j.val) :
    weighted k (q.vrow j) = F (2 * k) j.val / ((m : ℝ) * ((2 * k : ℕ) : ℝ)) := by
  have d := congrFun (q.wireV hm hp w (i := 2 * k) (by omega)) j
  rw [← sample_eq] at d
  simp only [Pi.smul_apply, smul_eq_mul, col] at d
  rw [map_sub, sample_Q j (by omega), q.weightV] at d
  rw [eq_div_iff (by have mm : 0 < m := (by omega); have kk : 0 < k := hk; positivity)]
  push_cast
  linarith

theorem lowerG (hm : 16 ∣ m) (hp : 13 ≤ m) (w : Wire m 1 (-1) F)
    (hk : 1 ≤ k) (j : Fin m) (e : 2 * k + 2 ≤ j.val) :
    weighted k (q.grow j) = 4 * m * F (2 * k) j.val / ((2 * k : ℕ) : ℝ) := by
  have d := congrFun (q.wireG hm hp w (i := 2 * k) (by omega)) j
  rw [← sample_eq] at d
  simp only [Pi.smul_apply, smul_eq_mul, col] at d
  have u : sample j ((m : M m) * Q (A m (-1)) (2 * k)) = 0 := by
    rw [show (m : M m) = sc (m : ℝ) by unfold sc; rw [map_natCast], map_sc, sample_Q j (by omega), mul_zero]
  rw [map_add, u, q.weightG] at d
  rw [eq_div_iff (by have : 0 < k := hk; positivity)]
  push_cast
  linarith

end Tr
end Fault.Arithmetic.Q2

/- Second-order integral Taylor bounds for shifts by four. -/
namespace Fault.Arithmetic.Q2
open Polynomial
variable {m : ℕ} {L : Op m} {x : Cen L} {p q : (Cen L)[X]}

structure Tay (x : Cen L) (p : (Cen L)[X]) : Prop where
  reg : RC (eval x p)
  der : RC (eval x (derivative p))
  high : ∃ v w, RC v ∧ RC w ∧ eval x (derivative (derivative p)) = 2 * v ∧
    eval (x - 4) p = eval x p - 4 * eval x (derivative p) + 16 * v + 64 * w

namespace Tay

theorem sub (a : Tay x p) (b : Tay x q) : Tay x (p - q) := by
  obtain ⟨v, w, hv, hw, e, d⟩ := a.high
  obtain ⟨u, z, hu, hz, f, g⟩ := b.high
  constructor
  · rw [eval_sub]; exact a.reg.sub b.reg
  · rw [derivative_sub, eval_sub]; exact a.der.sub b.der
  refine ⟨_, _, hv.sub hu, hw.sub hz, ?_, ?_⟩
  · rw [derivative_sub, derivative_sub, eval_sub, e, f]; ring
  · rw [derivative_sub, eval_sub, eval_sub, eval_sub, d, g]; ring

theorem timesX (a : Tay x p) (h : RC x) : Tay x (X * p) := by
  obtain ⟨v, w, hv, hw, e, d⟩ := a.high
  constructor
  · rw [eval_mul, eval_X]; exact h.mul a.reg
  · rw [derivative_mul, derivative_X, one_mul, eval_add, eval_mul, eval_X]
    exact a.reg.add (h.mul a.der)
  refine ⟨_, _, a.der.add (h.mul hv), ((h.sub (RC.lit 4)).mul hw).sub hv, ?_, ?_⟩
  · simp only [derivative_mul, derivative_add, derivative_X, one_mul,
      eval_add, eval_mul, eval_X, e]
    ring
  · simp only [derivative_mul, derivative_X, one_mul, eval_add, eval_mul, eval_X, d]
    ring

theorem zero (x : Cen L) : Tay x 0 := by
  constructor
  · simp; exact RC.zero
  · simp; exact RC.zero
  · exact ⟨0, 0, RC.zero, RC.zero, by simp, by simp⟩

theorem one (x : Cen L) : Tay x 1 := by
  constructor
  · simp; exact RC.one
  · simp; exact RC.zero
  · exact ⟨0, 0, RC.zero, RC.zero, by simp, by simp⟩

theorem two (x : Cen L) : Tay x 2 := by
  constructor
  · rw [eval_ofNat]; exact RC.lit 2
  · simp; exact RC.zero
  · exact ⟨0, 0, RC.zero, RC.zero, by simp, by simp [eval_ofNat]⟩

theorem pTay (h : RC x) (i : ℕ) : Tay x (P X i) := by
  induction i using twoStep with
  | z => exact zero x
  | s => exact one x
  | h i a b => rw [P2]; exact (b.timesX h).sub a

theorem qTay (h : RC x) (i : ℕ) : Tay x (Q X i) := by
  induction i using twoStep with
  | z => exact two x
  | s => simpa only [Q1, mul_one] using (one x).timesX h
  | h i a b => rw [Q2step]; exact (b.timesX h).sub a

theorem first (a : Tay x p) :
    ∃ u, RC u ∧ eval (x - 4) p = eval x p - 4 * eval x (derivative p) + 16 * u := by
  obtain ⟨v, w, hv, hw, _, d⟩ := a.high
  exact ⟨_, hv.add ((RC.lit 4).mul hw), by rw [d]; ring⟩

theorem basic (a : Tay x p) :
    ∃ u, RC u ∧ eval (x - 4) p = eval x p + 4 * u := by
  obtain ⟨u, h, e⟩ := a.first
  exact ⟨_, ((RC.lit 4).mul h).sub a.der, by rw [e]; ring⟩

end Tay

theorem jval_reg (h : RC x) (i : ℕ) : RC (jval x i 1) := (Tay.pTay h i).der

theorem p_shift (h : RC x) (i : ℕ) :
    ∃ u, RC u ∧ P (x - 4) i = P x i - 4 * jval x i 1 + 16 * u := by
  simpa only [evalP] using (Tay.pTay h i).first

theorem q_shift (h : RC x) (i : ℕ) :
    ∃ u, RC u ∧ Q (x - 4) i = Q x i + 4 * u := by
  simpa only [evalQ] using (Tay.qTay h i).basic

theorem q_deep (h : RC x) (i : ℕ) :
    ∃ u, RC u ∧ Q (x - 4) i = Q x i - 4 * (i : Cen L) * P x i + 8 * (i : Cen L) * jval x i 1 + 64 * u := by
  obtain ⟨v, w, _, hw, e, d⟩ := (Tay.qTay h i).high
  rw [diffQ, derivative_mul, derivative_natCast, zero_mul, zero_add, eval_mul, eval_natCast] at e
  rw [evalQ, evalQ, diffQ, eval_mul, eval_natCast, evalP] at d
  refine ⟨_, hw, ?_⟩
  change (i : Cen L) * jval x i 1 = 2 * v at e
  rw [d, mul_assoc 8, e]
  ring

end Fault.Arithmetic.Q2

namespace Fault.Arithmetic.Q2
variable {m i : ℕ} {F : Columns}

abbrev Mp (m : ℕ) := Cen (path m 1)

theorem Kp_times (m : ℕ) : Kp m * P (Kp m) m = 2 * P (Kp m) m := by
  apply from_head
  rw [act_mul, act_mul, P_head _ _ le_rfl, act_two, act_base]
  ext j
  change ((if j.val - 1 < m then (1 : ℝ) else 0) +
    (if e : j.val + 1 < m then (if j.val + 1 < m then 1 else 0) else 1 * (block m m) j)) =
    2 * (block m m) j
  unfold block
  split_ifs <;> first | omega | ring

theorem Kp_reflection (hp : 1 ≤ m) :
    ∃ r, RC r ∧ Q (Kp m) m = 2 * r ∧ r^2 = 1 := by
  let r := ((1 : ℝ) / 2) • Q (Kp m) m
  have e : Q (Kp m) m = 2 * r := by
    change _ = 2 * (half _ * Q (Kp m) m)
    rw [← mul_assoc, half_eq, one_mul]
  have a := Kp_square hp
  rw [e, mul_pow] at a
  refine ⟨r, Kp_half_reg hp, e, twice_cancel (twice_cancel ?_)⟩
  calc
    _ = (2 : Mp m)^2 * r^2 := by ring
    _ = _ := by rw [a]; ring

theorem Kp_shifted (hm : 16 ∣ m) (hp : 13 ≤ m) :
    ∃ y, RC y ∧ y * Q (A m 1) m = 2 := by
  obtain ⟨r, hr, e, g⟩ := Kp_reflection (m := m) (by omega)
  obtain ⟨u, hu, h⟩ := q_shift (Kp_reg m) m
  obtain ⟨v, hv, d⟩ := (hr.mul hu).unit
  refine ⟨_, hr.mul hv, ?_⟩
  rw [show A m 1 = -(Kp m - 4) by unfold A; ring, Qneg, even_pow (by omega), one_mul, h, e]
  calc
    _ = 2 * (r^2 + 2 * (r * u)) * v := by ring
    _ = _ := by rw [g, mul_assoc, d, mul_one]

theorem Kp_cancel (hm : 16 ∣ m) (hp : 13 ≤ m) : Canc (Q (A m 1) m) := by
  obtain ⟨y, _, e⟩ := Kp_shifted hm hp
  exact canc_scalar (a := 2) (y := y) (by norm_num) (by rw [castR, map_ofNat]; exact e)

theorem Kp_delta (hm : 16 ∣ m) (hp : 13 ≤ m) :
    ∃ u, RC u ∧ ((A m 1)^2 - 4) * P (A m 1) m = 8 * (P (Kp m) m + 2 * u) := by
  obtain ⟨r, hr, e, _⟩ := Kp_reflection (m := m) (by omega)
  obtain ⟨u, hu, h⟩ := p_shift (Kp_reg m) m
  let x := Kp m
  have hx : RC x := Kp_reg _
  let v := ((x - 4)^2 - 4) * u + (2 * x - 4) * jval x m 1 + P x m
  have hv : RC v := ((((hx.sub (RC.lit 4)).pow 2).sub (RC.lit 4)).mul hu).add
    ((((RC.lit 2).mul hx).sub (RC.lit 4)).mul (jval_reg hx m)) |>.add (hx.chebP m)
  obtain ⟨d, hd⟩ : 2 ∣ m := by omega
  have b : (m : Mp m) = 2 * (d : Mp m) := by
    simpa using congrArg (fun n : ℕ => (n : Mp m)) hd
  refine ⟨_, ((RC.nat d).mul hr).sub hv, ?_⟩
  rw [show A m 1 = -(Kp m - 4) by unfold A; ring, Pneg, even_pow (by omega), h]
  calc
    _ = -((x^2 - 4) * P x m) + 4 * ((x^2 - 4) * jval x m 1 + 2 * (x * P x m)) - 16 * v := by
      unfold v x; ring
    _ = _ := by rw [Kp_zero (by omega), jval_one, e, Kp_times, b]; ring

theorem solveH (hm : 16 ∣ m) (hp : 13 ≤ m) (w : Wire m 1 1 F) (hi : i ≤ m) :
    ∃ y u, RC y ∧ RC u ∧ (4 : ℝ) • col m F i =
      act (Q (A m 1) i - P (A m 1) i * (4 * (y * (P (Kp m) m + 2 * u)))) (pulse m 0) := by
  obtain ⟨u, hu, h⟩ := Kp_delta hm hp
  obtain ⟨y, hy, e⟩ := Kp_shifted hm hp
  refine ⟨_, _, hy, hu, ?_⟩
  let p := P (Kp m) m + 2 * u
  change ((A m 1)^2 - 4) * P (A m 1) m = 8 * p at h
  have d : Q (A m 1) m * (4 * (y * p)) = castR 1 * ((A m 1)^2 - 4) * P (A m 1) m := by
    rw [castR, map_one, one_mul, h]
    calc
      _ = 4 * (y * Q (A m 1) m) * p := by ring
      _ = _ := by rw [e]; ring
  simpa only [castR, map_one, one_mul, mul_one] using solveQ w hi _ 1 (Kp_cancel hm hp) d

theorem P_times_Kp (m i : ℕ) :
    P (A m 1) i * P (Kp m) m = (i : Mp m) * P (Kp m) m := by
  have e : A m 1 * P (Kp m) m = 2 * P (Kp m) m := by
    rw [sub_mul, Kp_times]; ring
  induction i using twoStep with
  | z => simp
  | s => simp
  | h i a b =>
    rw [P2, sub_mul, mul_assoc, b, a, mul_left_comm (A m 1), e]
    push_cast
    ring

end Fault.Arithmetic.Q2

/- The voltage whose transposed horizontal differences give H. It has
   a single half-unit source in the folded corner. -/
namespace Fault.Arithmetic.Q2

variable {m : ℕ} {a : Vec m}

def driven (a : Vec m) :=
  act (((A m (-1))^2 - 4) * P (A m (-1)) m) a = (1 / 2 : ℝ) • pulse m 0

def volt (a : Vec m) (j : ℕ) : Vec m :=
  act (stack (A m (-1)) (m - 1 - j)) a

theorem stack_first {R : Type*} [CommRing R] (x : R) (l : ℕ) :
    x * stack x (l + 1) = stack x (l + 1) + stack x l + (x^2 - 4) * P x (l + 2) := by
  have e := q_prev x (l + 1)
  have g : (x^2 - 4) * P x (l + 2) = x * Q x (l + 2) - 2 * Q x (l + 1) := by
    rw [e]; ring
  rw [stack, stack, g, Q2step x l]; ring

theorem stack_last {R : Type*} [CommRing R] (x : R) :
    x * stack x 0 = stack x 0 + stack x 1 := by
  rw [stack, stack, Q2step, Q0, Q1]; ring

theorem volt_step (hp : 13 ≤ m) (h : driven a) (j : Fin m) :
    act (A m (-1)) (volt a j.val) = volt a (j.val - 1)+
      (if j.val + 1 < m then volt a (j.val + 1) else volt a j.val)+
      (if j.val = 0 then (1 / 2 : ℝ) • pulse m 0 else 0) := by
  by_cases z : j.val = 0
  · rw [if_pos z, if_pos (by omega), z, Nat.zero_sub, Nat.zero_add]
    unfold volt
    rw [Nat.sub_zero, show m - 1 = m - 2 + 1 by omega, Nat.add_sub_cancel, ← act_mul,
      stack_first, act_add, act_add, show m - 2 + 2 = m by omega, h]
  rw [if_neg z, add_zero]
  split
  · unfold volt
    rw [← act_mul, show m - 1 - j.val = m - 1 - (j.val + 1) + 1 by omega,
      show m - 1 - (j.val - 1) = m - 1 - (j.val + 1) + 2 by omega, stack_step, act_sub,
      sub_add_cancel]
  · unfold volt
    rw [← act_mul, show m - 1 - j.val = 0 by omega, show m - 1 - (j.val - 1) = 1 by omega,
      stack_last, act_add, add_comm]

def u (hp : 13 ≤ m) (a : Vec m) (i : ℕ) : Vec m := fun j =>
  if h : i < m then volt a j.val ⟨i, h⟩ else -volt a j.val ⟨m - 1, by omega⟩

theorem u_at (hp : 13 ≤ m) {i : ℕ} (hi : i < m) (j : Fin m) :
    u hp a i j = volt a j.val ⟨i, hi⟩ := dif_pos hi

theorem u_last (hp : 13 ≤ m) (a : Vec m) : u hp a m = -u hp a (m - 1) := by
  ext j; rw [Pi.neg_apply, u_at hp (show m - 1 < m by omega), u, dif_neg (lt_irrefl m)]

theorem transpose_step (hp : 13 ≤ m) (h : driven a) {i : ℕ} (hi : i < m) :
    act (A m 1) (u hp a i) = u hp a (i - 1) + u hp a (i + 1)+
      (if i = 0 then (1 / 2 : ℝ) • pulse m 0 else 0) := by
  ext j
  have e := congrFun (volt_step hp h j) ⟨i, hi⟩
  rw [act_sub, act_four, act_base, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at e ⊢
  change 4 * volt a j.val ⟨i, hi⟩-
    (volt a j.val ⟨i - 1, by omega⟩ + (if h : i + 1 < m then volt a j.val ⟨i + 1, h⟩ else
     -1 * volt a j.val ⟨i, hi⟩)) = _ at e
  change 4 * u hp a i j - (u hp a i (left j)+
      (if h : j.val + 1 < m then u hp a i ⟨j.val + 1, h⟩ else 1 * u hp a i j)) = _
  simp only [Pi.add_apply, u_at hp hi, u_at hp (show i - 1 < m by omega), left] at e ⊢
  have source : ((if j.val = 0 then (1 / 2 : ℝ) • pulse m 0 else 0 : Vec m) ⟨i, hi⟩) =
      ((if i = 0 then (1 / 2 : ℝ) • pulse m 0 else 0 : Vec m) j) := by
    simp only [ite_apply, Pi.smul_apply, smul_eq_mul, pulse, Pi.zero_apply]
    split_ifs <;> first | rfl | ring
  rw [source] at e
  by_cases b : i + 1 < m
  · rw [dif_pos b] at e
    rw [u_at hp b]
    split_ifs at e ⊢ <;> linarith
  · rw [dif_neg b] at e
    have endv : u hp a (i + 1) j = -volt a j.val ⟨i, hi⟩ := by
      rw [show i + 1 = m by omega, u_last, Pi.neg_apply, u_at hp (by omega),
        show (⟨m - 1, by omega⟩ : Fin m) = ⟨i, hi⟩ from Fin.ext (show m - 1 = i by omega)]
    rw [endv]
    split_ifs at e ⊢ <;> linarith

end Fault.Arithmetic.Q2

namespace Fault.Arithmetic.Q2
variable {m : ℕ} {a : Vec m} {F : Columns}

def flux (hp : 13 ≤ m) (a : Vec m) (i : ℕ) : Vec m :=
  if i = 0 then (1 / 2 : ℝ) • pulse m 0 else u hp a (i - 1) - u hp a i

theorem flux_step (hp : 13 ≤ m) (h : driven a) {i : ℕ} (hi : 1 ≤ i) (b : i < m) :
    act (A m 1) (flux hp a i) = flux hp a (i + 1) + flux hp a (i - 1) := by
  rw [flux, if_neg (by omega), act_sub_v, transpose_step hp h (by omega),
    transpose_step hp h b, flux, if_neg (show i + 1 ≠ 0 by omega), flux,
    show i - 1 + 1 = i by omega, Nat.add_sub_cancel, if_neg (show i ≠ 0 by omega)]
  by_cases e : i - 1 = 0
  · rw [if_pos e, if_pos e, e, Nat.zero_sub]
    ext j; simp only [Pi.add_apply, Pi.sub_apply, Pi.zero_apply]; ring
  · rw [if_neg e, if_neg e]
    ext j; simp only [Pi.add_apply, Pi.sub_apply, Pi.zero_apply]; ring

theorem flux_last (hp : 13 ≤ m) (h : driven a) :
    act (A m 1) (flux hp a m) = (2 : ℝ) • flux hp a (m - 1) := by
  rw [flux, if_neg (by omega), u_last, act_sub_v, show
    act (A m 1) (-u hp a (m - 1)) = -act (A m 1) (u hp a (m - 1)) from map_neg _ _,
    transpose_step hp h (by omega), show m - 1 + 1 = m by omega, u_last, if_neg (by omega),
    flux, if_neg (by omega)]
  ext j
  simp only [Pi.add_apply, Pi.sub_apply, Pi.zero_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
  ring

theorem flux_q (hp : 13 ≤ m) (h : driven a) (l : ℕ) (hl : l ≤ m) :
    act (Q (A m 1) l) (flux hp a m) = (2 : ℝ) • flux hp a (m - l) := by
  induction l using twoStep with
  | z => simp
  | s => exact flux_last hp h
  | h l b c =>
    rw [Q2step, act_sub, act_mul, c (by omega), b (by omega), act_scale_v,
      flux_step hp h (i := m - (l + 1)) (by omega) (by omega),
      show m - (l + 1) + 1 = m - l by omega, show m - (l + 1) - 1 = m - (l + 2) by omega, smul_add]
    exact add_sub_cancel_left _ _

theorem flux_unique (hm : 16 ∣ m) (hp : 13 ≤ m) (h : driven a) (w : Wire m 1 1 F)
    (i : ℕ) (hi : i ≤ m) : col m F i = flux hp a i := by
  have b : col m F m = flux hp a m := by
    apply Kp_cancel hm hp
    rw [wire_q w _ le_rfl, flux_q hp h _ le_rfl, Nat.sub_self, wire_start w, flux,
      if_pos rfl, smul_smul]
    norm_num
  have e := flux_q hp h (m - i) (by omega)
  rw [← b, wire_q w _ (by omega), Nat.sub_sub_self hi] at e
  ext j
  exact mul_left_cancel₀ (by norm_num : (2 : ℝ) ≠ 0) (congrFun e j)

theorem flux_sample (hm : 16 ∣ m) (hp : 13 ≤ m) (h : driven a) (w : Wire m 1 1 F)
    {i : ℕ} (hi : 1 ≤ i) (b : i < m) (j : Fin m) :
    F i j.val = act ((2 - Km m) * P (Km m) i) (volt a j.val) ⟨0, by omega⟩ := by
  change col m F i j = _
  rw [flux_unique hm hp h w _ (by omega), flux, if_neg (by omega), Pi.sub_apply,
    u_at hp (show i - 1 < m by omega), u_at hp b]
  obtain ⟨l, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show i ≠ 0 by omega)
  rw [coord_delta, act_sub, Pi.sub_apply, coord_zero _ _ (⟨l, by omega⟩ : Fin m) rfl,
    coord_zero _ _ (⟨l + 1, by omega⟩ : Fin m) rfl]
  rfl

end Fault.Arithmetic.Q2

namespace Fault.Arithmetic.Q2
variable {m k l : ℕ} {f : Frame m} {F : Columns}

namespace Tr
variable (q : Tr f)

def seed : Vec m :=
  act (sc (-1 / 16) * f.t^2 * Q (Km m) (m - 1) * q.H) (pulse m 0)

theorem seed_ok (hm : 16 ∣ m) (hp : 13 ≤ m) : driven q.seed := by
  have e : ((A m (-1))^2 - 4) * P (A m (-1)) m*
      (sc (-1 / 16) * f.t^2 * Q (Km m) (m - 1) * q.H) = sc (1 / 2) := by
    rw [f.pa hm hp, f.delta_A, H]
    calc
      _ = -(4 * sc (-1 / 16)) * (Frame.z * f.t)^2*
          (Q (Km m) (m - 1) * P (Km m) m) * (f.d * q.di) * (C f.t * q.ci) := by ring
      _ = -(4 * sc (-1 / 16)) * 2 := by
        rw [f.zt, Km_inv (by omega), q.dd, q.cc, one_pow, mul_one, mul_one, mul_one]
      _ = _ := by
        unfold sc
        rw [← map_ofNat (algebraMap ℝ (M m)) 4, ← map_ofNat (algebraMap ℝ (M m)) 2,
          ← map_mul, ← map_neg, ← map_mul]
        norm_num
  rw [driven, seed, ← act_mul, e]
  exact act_real

theorem transposed (hm : 16 ∣ m) (hp : 13 ≤ m) (w : Wire m 1 1 F)
    (hk : 1 ≤ k) (j : Fin m) (e : 2 * k + 2 ≤ j.val) (el : m - j.val = l + 1) :
    8 * F (2 * k) j.val =
      theta hp (P (Km m) (2 * k) * ((2 - Km m) * f.t^2 * q.H * stack (A m (-1)) l)) := by
  rw [flux_sample hm hp (q.seed_ok hm hp) w (by omega) (by omega), volt,
    show m - 1 - j.val = l by omega, seed, ← act_mul, ← act_mul, theta_eq, pair_eq]
  let x := Q (Km m) (m - 1) * (P (Km m) (2 * k) *
      ((2 - Km m) * f.t^2 * q.H * stack (A m (-1)) l))
  rw [show (2 - Km m) * P (Km m) (2 * k)*
      stack (A m (-1)) l * (sc (-1 / 16) * f.t^2 * Q (Km m) (m - 1) * q.H) =
    castR (-1 / 16) * x by unfold x sc castR; ring, act_cast_mul, Pi.smul_apply, smul_eq_mul]
  unfold x
  ring

theorem lowerH (hm : 16 ∣ m) (hp : 13 ≤ m) (w : Wire m 1 1 F)
    (hk : 1 ≤ k) (j : Fin m) (e : 2 * k + 2 ≤ j.val) (el : m - j.val = l + 1) :
    weighted k (q.hrow hp l) = -4 * (F (2 * k) j.val / ((2 * k : ℕ) : ℝ)) := by
  have d := q.transposed hm hp w hk j e el
  rw [q.weightH] at d
  rw [← mul_div_assoc, eq_div_iff (by have : 0 < k := hk; positivity)]
  push_cast
  linarith

include q

theorem lower {H V T : Columns} (hm : 16 ∣ m) (hp : 16 ≤ m) (w : Quarter m H V T)
    (hk : 1 ≤ k) (j : Fin m) (e : 2 * k + 2 ≤ j.val) (c : ℝ) :
    Dossier m (2 * m) c (2 * k) j.val (H (2 * k) j.val / T (2 * k) j.val)
      (V (2 * k) j.val / T (2 * k) j.val) := by
  have b : 13 ≤ m := by omega
  let l := m - j.val - 1
  have el : m - j.val = l + 1 := by unfold l; omega
  exact rows_dossier hm hp (by omega) rfl
    (q.rowH hm b (k := k) (l := l) (by omega)) (q.rowV hm b j e el) (q.rowG hm b j e el)
    (q.lowerH hm b w.h hk j e el) (q.lowerV hm b w.v hk j e) (q.lowerG hm b w.t hk j e)

end Tr
end Fault.Arithmetic.Q2

/- Derivative at odd cuts. Q_(i+1)=P_(i+2)-P_i yields a two-term
   induction with no shifts in the row index. -/
noncomputable section
namespace Fault.Arithmetic.Q2

section
open Polynomial
variable {R : Type*} [CommRing R]

theorem dj_step (x : R) (i : ℕ) :
    jval x (i + 2) 1 = jval x i 1 + ((i + 1 : ℕ) : R) * P x (i + 1) := by
  have e : P (X : R[X]) (i + 2) = P X i + Q X (i + 1) := by
    rw [q_from_p, P2]; ring
  unfold jval
  rw [J_succ, J_zero, e, derivative_add, diffQ, eval_add, eval_mul, eval_natCast, evalP]
  rfl

theorem dj_one (x : R) : jval x 1 1 = 0 := by
  unfold jval
  rw [J_succ, J_zero, P1, derivative_one, eval_zero]

end

variable {m i : ℕ}

def tri (r : ℕ) := (r : ℝ) * ((r : ℝ) + 1)

theorem odd_der (k : ℕ) (j : Fin m) (h : 2 * k + 1 ≤ m) :
    sample j (jval (Km m) (2 * k + 1) 1) =
      if j.val < 2 * k then tri k - tri (j.val / 2) else 0 := by
  induction k with
  | zero => simp [dj_one]
  | succ k ih =>
    rw [show 2 * k.succ + 1 = 2 * k + 1 + 2 by omega, dj_step, map_add, ih (by omega),
      sample_eq j ((_ : M m) * P _ _), act_mul, act_nat, P_head _ _ (by omega),
      Pi.smul_apply, smul_eq_mul, block]
    by_cases a : j.val < 2 * k
    · rw [if_pos a, if_pos (by omega), if_pos (by omega)]
      unfold tri; push_cast; ring
    rw [if_neg a]
    by_cases b : j.val < 2 * k + 1 + 1
    · rw [if_pos b, if_pos (by omega), show j.val / 2 = k by omega]
      unfold tri; push_cast; ring
    rw [if_neg b, if_neg (by omega)]
    ring

theorem tri_div {r : ℕ} (h : r % 16 = 0 ∨ r % 16 = 15) : Modulo 2 4 (tri r) 0 := by
  have d : 16 ∣ r * (r + 1) := by
    rcases h with h|h
    · exact dvd_mul_of_dvd_left (Nat.dvd_of_mod_eq_zero h) _
    · exact dvd_mul_of_dvd_right (by omega) _
  obtain ⟨a, e⟩ := d
  have h := congrArg (fun n : ℕ => (n : ℝ)) e
  refine ⟨_, Regular.nat 2 a, ?_⟩
  simpa [tri, show (2 : ℝ)^4 = 16 by norm_num] using h

theorem odd_der_div (j : Fin m) (hi : i ≤ m) (h : i % 32 = 1 ∨ i % 32 = 31)
    (b : j.val % 32 = 0 ∨ j.val % 32 = 31) :
    Modulo 2 4 (sample j (jval (Km m) i 1)) 0 := by
  obtain ⟨k, rfl⟩ : ∃ k, i = 2 * k + 1 := ⟨i / 2, by omega⟩
  rw [odd_der _ _ hi]
  split
  · simpa only [sub_zero] using (tri_div (r := k) (by omega)).sub
      (tri_div (r := j.val / 2) (by omega))
  exact Modulo.zero _ _

end Fault.Arithmetic.Q2
