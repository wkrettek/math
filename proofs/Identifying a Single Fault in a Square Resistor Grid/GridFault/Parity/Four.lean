import GridFault.Parity.Eight

/-!
# Even cuts when the side is divisible by eight
-/

noncomputable section

/- Four powers of the inverse are enough for a mod-32 calculation. -/
namespace Fault.Arithmetic.Q2.Four
variable {m : ℕ}

theorem Km_power (h : 4 ∣ m) (hp : 1 ≤ m) :
    ∃ u v, RC u ∧ RC v ∧ (2 : Cen (path m (-1))) = 2 * Km m * u + Km m^4 * v := by
  obtain ⟨n, rfl⟩ := h
  let x := Km (4 * n)
  have r : RC x := Km_reg _
  have e : Q x (4 * n) = 0 := Km_zero hp
  conv_lhs at e => arg 2; rw [show 4 * n = 2 * (2 * n) by omega]
  rw [Qdouble, Qdouble] at e
  obtain ⟨b, hb, f⟩ := Q_factor ((((r.pow 2).sub (RC.lit 2)).pow 2).sub (RC.lit 2)) n
  refine ⟨_, _, ((RC.lit 2).mul r).mul hb, hb.neg, ?_⟩
  rw [f] at e
  calc
    _ = 2 - (2 + (((x^2 - 2)^2 - 2) - 2) * b) := by rw [e, sub_zero]
    _ = _ := by ring

theorem Km_inverse (h : 4 ∣ m) (hp : 1 ≤ m) :
    ∃ y, Km m * y = 1 ∧ ∀ a : ℕ, a ≤ 4 → RC (2 * y^a) := by
  obtain ⟨u, v, hu, hv, e⟩ := Km_power h hp
  let x := Km m
  let y := u + half _ * x^3 * v
  have f : x * y = 1 := by
    apply twice_cancel
    calc
      _ = 2 * x * u + (2 * half _) * x^4 * v := by unfold y; ring
      _ = 2 * 1 := by rw [half_eq, one_mul, mul_one]; exact e.symm
  refine ⟨y, f, ?_⟩
  intro a ha
  induction a with
  | zero => rw [pow_zero, mul_one]; exact RC.lit 2
  | succ a ih =>
    have d : x^4 * y^(a + 1) = x^(3 - a) := by
      calc
        _ = x^((3 - a) + (a + 1)) * y^(a + 1) := by rw [show 3 - a + (a + 1) = 4 by omega]
        _ = _ := by rw [pow_add, mul_assoc, ← mul_pow, f, one_pow, mul_one]
    have b : 2 * y^(a + 1) = (2 * y^a) * u + x^(3 - a) * v := by
      calc
        _ = (2 * x * u + x^4 * v) * y^(a + 1) := by rw [← e]
        _ = (2 * y^a) * u * (x * y) + (x^4 * y^(a + 1)) * v := by rw [pow_succ y]; ring
        _ = _ := by rw [f, d, mul_one]
    rw [b]
    exact ((ih (by omega)).mul hu).add (((Km_reg _).pow _).mul hv)

structure Frame (m : ℕ) where
  t : M m
  ht : RC t
  kt : Km m * t = 2
  depth : ∀ (a : ℕ), a < 4 → ∃ v, RC v ∧ t^(a + 1) = 2^a * v
  w : M m
  hw : RC w
  ww : W t * w = 1

namespace Frame
variable {m : ℕ}

theorem exists_frame (h : 4 ∣ m) (hp : 1 ≤ m) : Nonempty (Frame m) := by
  obtain ⟨y, hy, b⟩ := Km_inverse h hp
  have a : RC (2 * y) := by simpa only [pow_one] using b 1 (by decide)
  have d : ∀ l : ℕ, l < 4 → ∃ v, RC v ∧ (2 * y)^(l + 1) = 2^l * v := by
    intro l hl
    refine ⟨_, b (l + 1) hl, ?_⟩
    rw [mul_pow, pow_succ (2 : M m), mul_assoc]
  obtain ⟨v, hv, e⟩ := d 1 (by decide)
  obtain ⟨w, hw, ww⟩ := hv.neg.unit
  refine ⟨⟨2 * y, a, ?_, d, w, hw, ?_⟩⟩
  · rw [mul_left_comm, hy, mul_one]
  rw [W, e, pow_one, show 1 - 2 * v = 1 + 2*-v by ring, ww]

variable (f : Frame m)

def z : M m := half _ * Km m

theorem zt : z (m := m) * f.t = 1 := by
  rw [z, mul_assoc, f.kt, mul_comm, half_eq]

theorem xy : Km m = 2 * z (m := m) := by rw [z, ← mul_assoc, half_eq, one_mul]

theorem wreg : RC (W f.t) := RC.one.sub (f.ht.pow 2)

theorem breg : RC (B f.t) := RC.one.sub ((RC.lit 2).mul f.ht)

theorem creg : RC (C f.t) := (f.breg.pow 2).sub (f.ht.pow 2)

theorem series_unit {u : M m} (h : RC u) : IU (1 + f.t * u) := by
  obtain ⟨v, hv, e⟩ := f.depth 1 (by decide)
  rw [pow_one] at e
  exact h.nil_unit f.ht hv e

def d : M m := jetSum f.t f.w m β
def e : M m := jetSum f.t f.w m γ

theorem jet_order (r n : ℕ) :
    ∃ u, RC u ∧ jet f.t f.w n r = f.t^r * u := by
  induction r using twoStep with
  | z => exact ⟨1, RC.one, by simp [jet0]⟩
  | s => exact ⟨_, f.hw, by simp [jet1]⟩
  | h r a b =>
    obtain ⟨u, hu, e⟩ := a
    obtain ⟨v, hv, h⟩ := b
    have p := ((RC.lit (L := path m (-1)) 2).mul (RC.nat r)).add (.lit 3)
    have q := ((RC.nat (K := path m (-1)) n).pow 2).sub (((RC.nat r).add (.one)).pow 2)
    refine ⟨_, (f.hw).mul ((p.mul hv).add (q.mul hu)), ?_⟩
    rw [jet_step, e, h, pow_succ _ (r + 1), pow_succ _ r]
    ring

theorem reg_sum {s : Finset ℕ} {g : ℕ → M m} (a : ∀ r ∈ s, RC (g r)) :
    RC (∑ r ∈ s, g r) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact RC.zero
  | @insert t s h ih =>
    rw [Finset.sum_insert h]
    exact (a t (by simp)).add (ih (by intro r hr; exact a r (by simp [hr])))

theorem tail (g : ℕ → ℝ) (h : ∀ r, Regular 2 (g r)) (l : ℕ) (b : l ≤ m) :
    ∃ u, RC u ∧ jetSum f.t f.w m g =
      (∑ r ∈ Finset.range l, sc (g r) * jet f.t f.w m r) + f.t^l * u := by
  have s : ∀ r ∈ Finset.Ico l m, ∃ u, RC u ∧
      sc (g r) * jet f.t f.w m r = f.t^l * u := by
    intro r hr
    obtain ⟨v, a, e⟩ := f.jet_order r m
    refine ⟨_, (RC.real (K := path m (-1)) (h r)).mul ((f.ht.pow (r - l)).mul a), ?_⟩
    have c : f.t^r = f.t^l * f.t^(r - l) := by
      rw [← pow_add, Nat.add_sub_of_le (Finset.mem_Ico.mp hr).1]
    rw [e, c]; unfold sc castR; ring
  choose! u a e using s
  refine ⟨_, reg_sum a, ?_⟩
  rw [jetSum, ← Finset.sum_range_add_sum_Ico _ b, Finset.mul_sum]
  exact congrArg (_ + ·) (Finset.sum_congr rfl e)

theorem e_start (b : 1 ≤ m) : ∃ u, RC u ∧ f.e = 1 + f.t * u := by
  obtain ⟨u, a, e⟩ := f.tail γ γ_reg 1 b
  exact ⟨u, a, by simpa [Frame.e, γ, jet0, sc] using e⟩

theorem P_shift (b : 1 ≤ m) : P (Km m - 4) m = P (Km m) m * f.d :=
  jet_P f.kt f.ww (Km_zero b)

theorem Q_shift (b : 1 ≤ m) : Q (Km m - 4) m = -4 * (m : M m) * P (Km m) m * f.e :=
  jet_Q f.kt f.ww (Km_zero b)

end Frame

end Fault.Arithmetic.Q2.Four

namespace Fault.Arithmetic.Q2.Four

variable {m a : ℕ}

set_option maxHeartbeats 10000000 in
theorem check_head : ((List.range 8).all fun a =>
    (List.range 256).all fun l => if (l + 1) % 4 = 0 then
    ((U a (l + 1) + U a l - (if a = 0 then 2 else rhsU a (l + 1))) % 16 == 0)
    else true) = true := by decide +kernel

theorem u_head (ha : a < 8) (l : ℕ) (hm : (l + 1) % 4 = 0) :
    (U a (l + 1) + U a l - (if a = 0 then 2 else rhsU a (l + 1))) % 16 = 0 := by
  have h := List.all_eq_true.mp (List.all_eq_true.mp check_head a (List.mem_range.mpr ha))
    (l % 256) (List.mem_range.mpr (Nat.mod_lt _ (by decide)))
  have u := U_shift a l 0
  simp only [Nat.add_zero] at u
  rw [if_pos (by omega), beq_iff_eq] at h
  simp only [u, rhsU, U_shift] at h
  exact h

theorem modulus {r : ℤ} (h : r % 256 = 0) : r % 16 = 0 := by omega

theorem multiple16 {r : ℤ} (h : r % 16 = 0) :
    Regular 2 ((r : ℝ) / 16) := by
  obtain ⟨x, e⟩ := Int.dvd_of_emod_eq_zero h
  rw [e, Int.cast_mul, Int.cast_ofNat]
  convert Regular.int 2 x using 1; ring

theorem predicted_step (hm : 4 ∣ m) (hp : 13 ≤ m) (ha : a < 8) :
    ∃ v : Vec m, RV v ∧ act (Km m) (predicted m (a + 1)) =
      (2 : ℝ) • predicted m a + (16 : ℝ) • v := by
  refine ⟨fun j => ((act (Km m) (predicted m (a + 1))) j - 2 * predicted m a j) / 16, ?_, ?_⟩
  · intro j
    change Regular 2 ((predicted m (a + 1) (left j) +
      (if h : j.val + 1 < m then predicted m (a + 1) ⟨j.val + 1, h⟩ else
        (-1 : ℝ) * predicted m (a + 1) j) - 2 * predicted m a j) / 16)
    rw [predicted_succ, left]
    by_cases h : j.val = 0
    · rw [dif_pos (by omega), predicted_succ, predicted_head _ _ h]
      have h1 := u_head ha (m - 1) (by omega)
      rw [show m - 1 + 1 = m by omega] at h1
      have c := multiple16 h1
      simpa only [Int.cast_sub, Int.cast_add, h, Nat.zero_add, Nat.zero_sub, Nat.sub_zero] using c
    rw [predicted_rhs _ _ h]
    split
    · rw [predicted_succ]
      have c := multiple16 (modulus (U_data ha (m - (j.val + 1))).1)
      rw [show m - (j.val + 1) + 2 = m - (j.val - 1) by omega,
        show m - (j.val + 1) + 1 = m - j.val by omega, Int.cast_sub, Int.cast_add] at c
      exact c
    · rw [predicted_succ, neg_one_mul]
      change Regular 2 (((U a (m - (j.val - 1)) : ℝ) + -(U a (m - j.val) : ℝ) -
        (rhsU a (m - j.val) : ℝ)) / 16)
      rw [show m - (j.val - 1) = 2 by omega, show m - j.val = 1 by omega, ← sub_eq_add_neg]
      simpa only [Int.cast_sub] using multiple16 (modulus (U_end ha).1)
  · ext j
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring

theorem predicted_ok (f : Frame m) (hm : 4 ∣ m) (hp : 13 ≤ m) (ha : a ≤ 8) :
    ∃ v : Vec m, RV v ∧ act (f.t^a) (pulse m 0) = predicted m a + (8 : ℝ) • v := by
  induction a with
  | zero => exact ⟨0, RV.zero, by simp [predicted_zero]⟩
  | succ a ih =>
    obtain ⟨u, hu, e⟩ := ih (by omega)
    obtain ⟨v, hv, b⟩ := predicted_step hm hp (a := a) (by omega)
    have d := congrArg (act f.t) b
    rw [← act_mul, mul_comm, f.kt, act_two, act_add_v, act_scale_v, act_scale_v] at d
    refine ⟨_, (f.ht.ap hu).sub (f.ht.ap hv), ?_⟩
    rw [pow_succ', act_mul, e, act_add_v, act_scale_v]
    ext j
    have c := congrFun d j
    simp only [Pi.smul_apply, smul_eq_mul, Pi.add_apply, Pi.sub_apply] at c ⊢
    linarith

theorem moment (f : Frame m) (hm : 4 ∣ m) (hp : 13 ≤ m) (ha : a < 8) (j : Fin m) :
    Modulo 2 3 (act (f.t^(a + 1)) (pulse m 0) j) (U a (m - j.val)) := by
  obtain ⟨v, hv, e⟩ := predicted_ok f hm hp (a := a + 1) ha
  refine ⟨_, hv j, ?_⟩
  rw [e, Pi.add_apply, predicted_succ, Pi.smul_apply, smul_eq_mul]
  norm_num

def shortValue (l : ℕ) := 4 * (5 * U 0 l + 2 * U 1 l)

theorem low_table : ((List.range 256).all fun l =>
    (shortValue l - (digit 195442834131220 ((4 + 8 - l % 8) % 8) : ℤ)) % 32 == 0) = true := by
  decide +kernel

theorem low (hm : m % 8 = 4) (j : Fin m) :
    (shortValue (m - j.val) - (digit 195442834131220 (j.val % 8) : ℤ)) % 32 = 0 := by
  let l := m - j.val
  have z := List.all_eq_true.mp low_table (l % 256) (List.mem_range.mpr (Nat.mod_lt _ (by decide)))
  have r (a : ℕ) : U a (l % 256) = U a l := by simpa using U_shift a l 0
  have b : (4 + 8 - l % 256 % 8) % 8 = j.val % 8 := by unfold l; omega
  simp only [b, shortValue, r, beq_iff_eq] at z
  exact z

end Fault.Arithmetic.Q2.Four

namespace Fault.Arithmetic.Q2.Four
variable {m : ℕ} {T : Columns}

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

theorem pa (hm : 4 ∣ m) (hp : 13 ≤ m) :
    P (A m (-1)) m = -(P (Km m) m) * f.d := by
  rw [show A m (-1) = -(Km m - 4) by unfold A; ring, Pneg, even_pow (by omega),
    f.P_shift (by omega)]
  ring

theorem qa (hm : 4 ∣ m) (hp : 13 ≤ m) :
    Q (A m (-1)) m = -4 * (m : M m) * P (Km m) m * f.e := by
  rw [show A m (-1) = -(Km m - 4) by unfold A; ring, Qneg, even_pow (by omega),
    f.Q_shift (by omega), one_mul]

theorem inverse (hp : 13 ≤ m) : IU f.e := by
  obtain ⟨v, hv, p⟩ := f.e_start (by omega)
  rw [p]
  exact f.series_unit hv

theorem wire (hm : 4 ∣ m) (hp : 13 ≤ m) (w : Wire m 1 (-1) T)
    {u : M m} (hu : f.e * u = 1) (j : Fin m) :
    16 * m * T 1 j.val = sample j (Km m^2 * (-C f.t * f.d * u)) + 4 * m * sample j (A m (-1)) := by
  have cancel : Canc (Q (A m (-1)) m) := by
    apply canc_scalar (y := Q (Km m) (m - 1) * u) (a := -8 * (m : ℝ)) (by
      have : 0 < m := by omega
      exact mul_ne_zero (by norm_num) (by positivity))
    rw [f.qa hm hp]
    calc
      _ = -4 * (m : M m) * (Q (Km m) (m - 1) * P (Km m) m) * (f.e * u) := by ring
      _ = _ := by
        rw [Km_inv (by omega), hu, mul_one, castR, map_mul, map_neg, map_ofNat, map_natCast]
        ring
  let x := -C f.t * f.d * u
  have e : Q (A m (-1)) m* -(Frame.z^2 * x) =
      castR (m : ℝ) * ((A m (-1))^2 - 4) * P (A m (-1)) m := by
    unfold x
    rw [f.pa hm hp, f.qa hm hp, f.delta_A, castR, map_natCast]
    calc
      _ = (m : M m) * (4 * Frame.z^2 * C f.t) * (-(P (Km m) m) * f.d) * (f.e * u) := by ring
      _ = _ := by rw [hu, mul_one]
  have d := congrFun (solveQ w (i := 1) (by omega) _ _ cancel e) j
  rw [castR, map_natCast, mul_neg, sub_neg_eq_add, Q1, P1, one_mul, ← sample_eq, map_add,
    show (m : M m) = sc (m : ℝ) by unfold sc; rw [map_natCast], map_sc,
    Pi.smul_apply, smul_eq_mul] at d
  have r : sample j (Km m^2 * x) = 4 * sample j (Frame.z^2 * x) := by
    rw [Frame.xy, mul_pow, show (2 : M m)^2 = 4 by norm_num, mul_assoc, map_num _ 4]
  change 4 * (m : ℝ) * T 1 j.val = _ at d
  change 16 * m * T 1 j.val = sample j (Km m^2 * x) + 4 * m * sample j (A m (-1))
  rw [r]; linarith

end Frame
end Fault.Arithmetic.Q2.Four

/- Divide out the common odd denominator of the six leading terms.
The polynomial identity below is over an arbitrary commutative ring. -/
namespace Fault.Arithmetic.Q2.Four
variable {R : Type*} [CommRing R]

def J6 (t n : R) : ℕ → R
| 0 => 1
| 1 => t
| r + 2 => t * ((2 * (r : R) + 3) * J6 t n (r + 1) + t * W t * (n^2 - ((r : R) + 1)^2) * J6 t n r)

theorem jet_scale {t w : R} (h : W t * w = 1) (m r : ℕ) :
    W t ^ r * jet t w m r = J6 t (m : R) r := by
  induction r using twoStep with
  | z => simp [J6, jet0]
  | s => rw [jet1, pow_one, mul_left_comm, h, mul_one, J6]
  | h r a b =>
    rw [J6, jet_step, ← a, ← b]
    calc
      _ = W t * w * (t * ((2 * (r : R) + 3) * (W t^(r + 1) * jet t w m (r + 1))+
        t * W t * ((m : R)^2 - ((r : R) + 1)^2) * (W t^r * jet t w m r))) := by ring
      _ = _ := by rw [h, one_mul]

def d6 (t n : R) : R :=
  45 * W t^5 + 90 * W t^4 * t + 90 * W t^3 * J6 t n 2+
  60 * W t^2 * J6 t n 3 + 30 * W t * J6 t n 4 + 12 * J6 t n 5

def e6 (t n : R) : R :=
  45 * W t^5 + 45 * W t^4 * t + 30 * W t^3 * J6 t n 2+
  15 * W t^2 * J6 t n 3 + 6 * W t * J6 t n 4 + 2 * J6 t n 5

def L (t : R) : R := -1 + 3 * t + 2 * t^2 + 5 * t^3 + 2 * t^4

def small (t k : R) : R :=
  120 * k^2 + 15 + 45 * t + (768 * k^4 - 480 * k^2 - 18) * t^2 + (1536 * k^4 + 720 * k^2 - 141) * t^3

def tail (t k : R) : R :=
  (-153600 * k^4 - 68160 * k^2 - 2205) + (162816 * k^4 + 173760 * k^2 + 8394) * t+
  (304128 * k^4 - 83040 * k^2 - 16563) * t^2 + (-354816 * k^4 - 10080 * k^2 + 29241) * t^3+
  (-175104 * k^4 + 168960 * k^2 - 12621) * t^4 + (172032 * k^4 - 161280 * k^2 + 13548) * t^5+
  (21504 * k^4 - 17760 * k^2 + 1431) * t^6 + (7680 * k^4 - 8160 * k^2 + 615) * t^7+
  (-3072 * k^4 + 2880 * k^2 - 258) * t^8

set_option maxHeartbeats 2500000 in
theorem identity (t k : R) :
    C t * d6 t (4 * k) + L t * e6 t (4 * k) = 8 * t^2 * small t k + t^6 * tail t k := by
  simp only [C, B, d6, e6, J6, L, small, tail, W]
  norm_num
  ring

variable {m : ℕ}

theorem regular (t k : M m) (a : RC t) (b : RC k) :
    RC (L t) ∧ RC (small t k) ∧ RC (tail t k) := by
  unfold L small tail
  refine ⟨?_, ?_, ?_⟩ <;> regular_poly

end Fault.Arithmetic.Q2.Four

namespace Fault.Arithmetic.Q2.Four
variable {m : ℕ} (f : Frame m)

theorem scale_sum (g : ℕ → ℝ) (h : ∀ r, Regular 2 (g r)) (b : 6 ≤ m) :
    ∃ u, RC u ∧ 45 * W f.t^5 * jetSum f.t f.w m g =
      (∑ r ∈ Finset.range 6, sc (45 * g r) * W f.t^(5 - r) * J6 f.t (m : M m) r) + f.t^6 * u := by
  obtain ⟨u, a, e⟩ := f.tail g h 6 b
  refine ⟨_, ((RC.lit 45).mul (f.wreg.pow 5)).mul a, ?_⟩
  rw [e, mul_add, Finset.mul_sum]
  congr 1
  · apply Finset.sum_congr rfl
    intro r hr
    have q : W f.t^(5 - r) * W f.t^r = W f.t^5 := by
      rw [← pow_add, Nat.sub_add_cancel (show r ≤ 5 by exact Nat.le_of_lt_succ (Finset.mem_range.mp hr))]
    rw [← jet_scale f.ww]
    unfold sc
    rw [map_mul, map_ofNat]
    conv_lhs => rw [← q]
    ring
  · ring

theorem d_approx (b : 6 ≤ m) :
    ∃ u, RC u ∧ 45 * W f.t^5 * f.d = d6 f.t (m : M m) + f.t^6 * u := by
  obtain ⟨u, a, e⟩ := scale_sum f β β_reg b
  refine ⟨u, a, ?_⟩
  have h0 : 45 * β 0 = (45 : ℝ) := by norm_num [β, Nat.factorial]
  have h1 : 45 * β 1 = (90 : ℝ) := by norm_num [β, Nat.factorial]
  have h2 : 45 * β 2 = (90 : ℝ) := by norm_num [β, Nat.factorial]
  have h3 : 45 * β 3 = (60 : ℝ) := by norm_num [β, Nat.factorial]
  have h4 : 45 * β 4 = (30 : ℝ) := by norm_num [β, Nat.factorial]
  have h5 : 45 * β 5 = (12 : ℝ) := by norm_num [β, Nat.factorial]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, h0, h1, h2, h3, h4, h5,
    sc, map_ofNat] at e
  unfold Frame.d d6
  rw [e]
  norm_num [show J6 f.t (m : M m) 0 = 1 by rfl, show J6 f.t (m : M m) 1 = f.t by rfl]

theorem e_approx (b : 6 ≤ m) :
    ∃ u, RC u ∧ 45 * W f.t^5 * f.e = e6 f.t (m : M m) + f.t^6 * u := by
  obtain ⟨u, a, e⟩ := scale_sum f γ γ_reg b
  refine ⟨u, a, ?_⟩
  have h0 : 45 * γ 0 = (45 : ℝ) := by norm_num [γ, Nat.factorial]
  have h1 : 45 * γ 1 = (45 : ℝ) := by norm_num [γ, Nat.factorial]
  have h2 : 45 * γ 2 = (30 : ℝ) := by norm_num [γ, Nat.factorial]
  have h3 : 45 * γ 3 = (15 : ℝ) := by norm_num [γ, Nat.factorial]
  have h4 : 45 * γ 4 = (6 : ℝ) := by norm_num [γ, Nat.factorial]
  have h5 : 45 * γ 5 = (2 : ℝ) := by norm_num [γ, Nat.factorial]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, h0, h1, h2, h3, h4, h5,
    sc, map_ofNat] at e
  unfold Frame.e e6
  rw [e]
  norm_num [show J6 f.t (m : M m) 0 = 1 by rfl, show J6 f.t (m : M m) 1 = f.t by rfl]

theorem remainder (hm : 4 ∣ m) (hp : 6 ≤ m) :
    ∃ v, RC v ∧ 45 * W f.t^5 * (C f.t * f.d + L f.t * f.e) = 8 * f.t^2 * v := by
  obtain ⟨a, x, p⟩ := d_approx f hp
  obtain ⟨b, y, q⟩ := e_approx f hp
  obtain ⟨k, hk⟩ := hm
  have e : (m : M m) = 4 * (k : M m) := by rw [hk]; push_cast; rfl
  obtain ⟨hl, hs, ht⟩ := regular _ _ f.ht (RC.nat k)
  obtain ⟨c, hc, r⟩ := f.depth 3 (by decide)
  norm_num at r
  refine ⟨_, hs.add (hc.mul ((ht.add (f.creg.mul x)).add (hl.mul y))), ?_⟩
  calc
    _ = C f.t * (45 * W f.t^5 * f.d) + L f.t * (45 * W f.t^5 * f.e) := by ring
    _ = (C f.t * d6 f.t (4 * k) + L f.t * e6 f.t (4 * k)) + f.t^6 * (C f.t * a + L f.t * b) := by
      rw [p, q, e]; ring
    _ = _ := by rw [identity, show f.t^6 = f.t^2 * (8 * c) by rw [← r]; ring]; ring

theorem main_error (hm : 4 ∣ m) (hp : 6 ≤ m) {u : M m} (hu : RC u) (e : f.e * u = 1) :
    ∃ v, RC v ∧ Km m^2 * (-C f.t * f.d * u) = Km m^2 * L f.t + 32 * v := by
  obtain ⟨a, ha, d⟩ := remainder f hm hp
  let inv : M m := castR (1 / 45)
  have hi : RC inv := RC.real (by simpa using (Regular.one 2).div_odd (r := 45) (by decide))
  have he : 45 * inv = 1 := by
    unfold inv castR
    rw [← map_ofNat (algebraMap ℝ (M m)) 45, ← map_mul, show (45 : ℝ) * (1 / 45) = 1 by norm_num, map_one]
  refine ⟨_, (((hi.mul (f.hw.pow 5)).mul ha).mul hu).neg, ?_⟩
  have z : 45 * W f.t^5 * (inv * f.w^5) = 1 := by
    rw [mul_mul_mul_comm, he, ← mul_pow, f.ww, one_pow, mul_one]
  have r : Km m^2 * (C f.t * f.d + L f.t * f.e) * u =
      32 * (inv * f.w^5 * a * u) := by
    calc
      _ = Km m^2 * ((45 * W f.t^5) * (C f.t * f.d + L f.t * f.e)) * (inv * f.w^5) * u := by
        conv_lhs => rw [← mul_one (Km m^2), ← z]
        ring
      _ = 8 * (Km m * f.t)^2 * (inv * f.w^5 * a * u) := by rw [d]; ring
      _ = _ := by rw [f.kt]; ring
  calc
    _ = Km m^2 * L f.t * (f.e * u) - Km m^2 * (C f.t * f.d + L f.t * f.e) * u := by ring
    _ = _ := by rw [e, r]; ring

end Fault.Arithmetic.Q2.Four

/- At half-sides congruent to four modulo eight the first two rows of
the first column shift by 16. The correction travels on two diagonals. -/
namespace Fault.Arithmetic.Q2.Four

def Z4 (m i j : ℕ) := Z m i j +
  (if 0 < i ∧ i < m ∧ (j + 1 = i ∨ j = i) ∧ ¬(i + 1 = m ∧ j + 1 = m) then 16 else 0)

def head4 (j : ℕ) := initT j + (if j = 0 ∨ j = 1 then 16 else 0)

def checkStep (m i j : ℕ) : Bool :=
  if i = 0 then Z4 m 1 j == head4 j else
  (Z4 m (i + 1) j + Z4 m (i - 1) j + Z4 m i (j - 1) +
    (if j + 1 < m then Z4 m i (j + 1) else 63 * Z4 m i j)) % 32 == 4 * Z4 m i j % 32

def checkGrid (m : ℕ) :=
  (List.range m).all fun i => (List.range m).all fun j => checkStep m i j

set_option maxHeartbeats 20000000

private theorem g12 : checkGrid 12 = true := by decide +kernel

private theorem g20 : checkGrid 20 = true := by decide +kernel

private theorem g28 : checkGrid 28 = true := by decide +kernel

private theorem g36 : checkGrid 36 = true := by decide +kernel

private theorem g44 : checkGrid 44 = true := by decide +kernel

private theorem g52 : checkGrid 52 = true := by decide +kernel

private theorem g60 : checkGrid 60 = true := by decide +kernel

private theorem g68 : checkGrid 68 = true := by decide +kernel

theorem small_step (m i j : ℕ) (hm : m % 8 = 4) (lo : 12 ≤ m) (hm' : m ≤ 68) (hi : i < m) (hj : j < m) :
    checkStep m i j = true := by
  have h : checkGrid m = true := by
    rcases (show m = 12 ∨ m = 20 ∨ m = 28 ∨ m = 36 ∨ m = 44 ∨ m = 52 ∨ m = 60 ∨ m = 68 by omega) with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact g12
    · exact g20
    · exact g28
    · exact g36
    · exact g44
    · exact g52
    · exact g60
    · exact g68
  unfold checkGrid at h
  exact List.all_eq_true.mp (List.all_eq_true.mp h i (List.mem_range.mpr hi)) j
    (List.mem_range.mpr hj)

set_option maxHeartbeats 800000

private def Shift (c k a b : ℕ) :=
  (a + k ≤ c ∧ a = b) ∨ (c + 16 + k ≤ a ∧ b + 16 = a)

private def Out (c a : ℕ) := a + 4 ≤ c ∨ c + 20 ≤ a
private def shrink (c a : ℕ) := if a ≤ c then a else a - 16

private theorem z_shift {m i j n u v c : ℕ}
    (hc : 4 ≤ c) (hm : c + 20 ≤ m) (hn : n + 16 = m)
    (hi : Shift c 3 i u) (hj : Shift c 3 j v) : Z4 m i j = Z4 n u v := by
  unfold Shift at hi hj
  have hr : rightSide i j = rightSide u v := by
    have hi8 : i % 8 = u % 8 := by omega
    have hj8 : j % 8 = v % 8 := by omega
    have hi16 : i % 16 = u % 16 := by omega
    unfold rightSide
    simp only [show (j + 3 ≤ i) ↔ (v + 3 ≤ u) by omega, show (i + 2 ≤ j) ↔ (u + 2 ≤ v) by omega]
    split
    · unfold above; rw [hi8, hj8]
    split
    · unfold below; rw [hi8, hj8]
    unfold strip
    rw [hi16, show j + 2 - i = v + 2 - u by omega]
  unfold Z4 Z
  simp only [show (i = 0) ↔ (u = 0) by omega,
      show (i = 1 ∧ j = 0) ↔ (u = 1 ∧ v = 0) by omega,
      show (i + 1 = m ∧ j + 1 = m) ↔ (u + 1 = n ∧ v + 1 = n) by omega,
      show (i = m ∧ j + 2 = m) ↔ (u = n ∧ v + 2 = n) by omega,
      show (i = m ∧ j + 1 = m) ↔ (u = n ∧ v + 1 = n) by omega, hr,
      show (0 < i) ↔ (0 < u) by omega, show (i < m) ↔ (u < n) by omega,
      show (j + 1 = i ∨ j = i) ↔ (v + 1 = u ∨ v = u) by omega]

private theorem step_shift {m i j n u v c : ℕ}
    (hc : 4 ≤ c) (hm : c + 20 ≤ m) (hn : n + 16 = m)
    (hi : Shift c 4 i u) (hj : Shift c 4 j v) :
    checkStep m i j = checkStep n u v := by
  unfold Shift at hi hj
  have h {i j u v : ℕ} := z_shift (i := i) (j := j) (u := u) (v := v) hc hm hn
  have xi : Shift c 3 i u := by unfold Shift; omega
  have xj : Shift c 3 j v := by unfold Shift; omega
  have e : head4 j = head4 v := by
    unfold head4 initT
    simp only [show j % 8 = v % 8 by omega, show (j = 0) ↔ (v = 0) by omega,
      show (j = 1) ↔ (v = 1) by omega, show (j = 2) ↔ (v = 2) by omega]
  unfold checkStep
  simp only [show (i = 0) ↔ (u = 0) by omega, show (j + 1 < m) ↔ (v + 1 < n) by omega, e,
      h (i := 1) (u := 1) (by unfold Shift; omega) xj,
      h (i := i + 1) (u := u + 1) (by unfold Shift; omega) xj,
      h (i := i - 1) (u := u - 1) (by unfold Shift; omega) xj,
      h (j := j + 1) (v := v + 1) xi (by unfold Shift; omega),
      h (j := j - 1) (v := v - 1) xi (by unfold Shift; omega),
      h xi xj]

theorem step_ok (m i j : ℕ) (hm : m % 8 = 4) (lo : 12 ≤ m) (hi : i < m) (hj : j < m) :
    checkStep m i j = true := by
  induction m using Nat.strong_induction_on generalizing i j with
  | h m ih =>
    by_cases small : m ≤ 68
    · exact small_step m i j hm lo small hi hj
    have hc : ∃ c, 4 ≤ c ∧ c + 20 ≤ m ∧ Out c i ∧ Out c j := by
      unfold Out
      by_cases h : (i + 4 ≤ 4 ∨ 4 + 20 ≤ i) ∧ (j + 4 ≤ 4 ∨ 4 + 20 ≤ j)
      · exact ⟨4, by omega⟩
      by_cases h' : (i + 4 ≤ 28 ∨ 28 + 20 ≤ i) ∧ (j + 4 ≤ 28 ∨ 28 + 20 ≤ j)
      · exact ⟨28, by omega⟩
      exact ⟨52, by omega⟩
    obtain ⟨c, a, b, d, e⟩ := hc
    have hs : ∀ r, Out c r → Shift c 4 r (shrink c r) := by
      intro r h
      unfold Out at h
      unfold Shift shrink
      split <;> omega
    rw [step_shift a b (n := m - 16) (by omega) (hs i d) (hs j e)]
    apply ih (m - 16) (by omega) _ _ (by omega) (by omega)
    · unfold Out at d; unfold shrink; split <;> omega
    · unfold Out at e; unfold shrink; split <;> omega

theorem propagate {m : ℕ} {T : Columns} (t : Wire m 1 (-1) T)
    (hm : m % 8 = 4) (hp : 16 ≤ m)
    (init : ∀ j, j < m → Modulo 2 5 (16 * m * T 1 j) (head4 j)) :
    ∀ i, i ≤ m → ∀ j, j < m → Modulo 2 5 (16 * m * T i j) (Z4 m i j) := by
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    intro hi j hj
    by_cases z0 : i = 0
    · subst i
      rw [t.start j hj]
      have z : Z4 m 0 j = 0 := by simp [Z4, Z]
      rw [z]
      split
      · obtain ⟨d, rfl⟩ : 4 ∣ m := by omega
        refine ⟨_, Regular.nat 2 d, ?_⟩
        norm_num; ring
      · simp; exact Modulo.zero 2 5
    by_cases z1 : i = 1
    · subst i
      have h := step_ok m 0 j hm (by omega) (by omega) hj
      simp [checkStep] at h
      rw [h]
      exact init j hj
    obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero z0
    have h := step_ok m r j hm (by omega) (by omega) hj
    simp only [checkStep, if_neg (by omega : r ≠ 0), beq_iff_eq] at h
    have v := ih r (by omega) (by omega)
    have up : Modulo 2 5
        (16 * m * (if j + 1 < m then T r (j + 1) else -1 * T r j))
        ((if j + 1 < m then Z4 m r (j + 1) else 63 * Z4 m r j : ℕ) : ℤ) := by
      split
      · exact v _ (by omega)
      · have b := (v j hj).neg
        rw [neg_one_mul, mul_neg]
        apply b.changeInt
        push_cast
        exact ⟨-2 * (Z4 m r j : ℤ), by ring⟩
    have f := ((((Modulo.int 2 5 4).mul (v j hj)).sub
      (ih (r - 1) (by omega) (by omega) j hj)).sub (v (j - 1) (by omega))).sub up
    have e := t.step r (by omega) (by omega) j hj
    rw [show T (r + 1) j = 4 * T r j - T (r - 1) j - T r (j - 1)-
        (if j + 1 < m then T r (j + 1) else -1 * T r j) by linarith]
    convert f.changeInt (s := (Z4 m (r + 1) j : ℤ)) ?_ using 1
    · by_cases hb : j + 1 < m <;> simp [hb] <;> ring
    · by_cases hb : j + 1 < m <;> simp [hb] at h ⊢ <;> omega

end Fault.Arithmetic.Q2.Four

/- Translate the short expansion into actual current samples and
account for the boundary correction when m ≡ 4 (mod 8). -/
namespace Fault.Arithmetic.Q2.Four
variable {m : ℕ} {T : Columns}

def delta (j : ℕ) : ℤ := if j = 0 then 12 else if j = 1 then 5 else if j = 2 then -1 else 0
def shift (j : ℕ) : ℤ := if j = 0 then 3 else if j = 1 then -1 else 0

theorem sample_eqs (hp : 13 ≤ m) (j : Fin m) :
    sample j (-(Km m)^2 + 6 * Km m + 8) = (delta j.val : ℝ) ∧
    sample j (A m (-1)) = (shift j.val : ℝ) := by
  have p : -(Km m)^2 + 6 * Km m + 8 = -Q (Km m) 2 + 6 * Q (Km m) 1 + 6 * 1 := by
    rw [Q2step _ 0, Q1, Q0]; ring
  have q : A m (-1) = 4 * 1 - Q (Km m) 1 := by unfold A; rw [Q1]; ring
  constructor
  · rw [p, map_add, map_add, map_neg, map_num _ 6, map_num _ 6, sample_eq,
      sample_eq, sample_eq, Q_head _ (by decide) (by omega), Q_head _ (by decide) (by omega),
      act_one, Pi.add_apply, Pi.add_apply]
    unfold pulse delta
    norm_num
    split_ifs <;> first | omega | norm_num
  rw [q, map_sub, map_num _ 4, sample_eq, sample_eq, Q_head _ (by decide) (by omega), act_one,
      Pi.add_apply]
  unfold pulse shift
  norm_num
  split_ifs <;> first | omega | norm_num

theorem short_sample (f : Frame m) (hm : 4 ∣ m) (hp : 13 ≤ m) (j : Fin m) :
    Modulo 2 5 (sample j (Km m^2 * L f.t)) (delta j.val + shortValue (m - j.val)) := by
  have r : Km m^2 * L f.t = (-(Km m)^2 + 6 * Km m + 8) + 4 * (5 * f.t + 2 * f.t^2) := by
    calc
      _ = -(Km m)^2 + 3 * Km m * (Km m * f.t) + (Km m * f.t)^2 * (2 + 5 * f.t + 2 * f.t^2) := by
        unfold L; ring
      _ = _ := by rw [f.kt]; ring
  have a := moment f hm hp (a := 0) (by decide) j
  have b := moment f hm hp (a := 1) (by decide) j
  rw [Nat.zero_add, pow_one] at a
  have p := (((Modulo.int 2 3 5).mul a).add ((Modulo.int 2 3 2).mul b)).twice.twice
  rw [r, map_add, (sample_eqs hp j).1, map_num _ 4, map_add, map_num _ 5, map_num _ 2]
  apply (Modulo.int _ _ _).add
  unfold shortValue
  rw [sample_eq, sample_eq]
  simpa only [Int.cast_ofNat, ← mul_assoc, show (2 : ℝ) * 2 = 4 by norm_num,
    show (2 : ℤ) * 2 = 4 by norm_num] using p

theorem initial (hm : m % 8 = 4) (hp : 13 ≤ m) (w : Wire m 1 (-1) T) (j : Fin m) :
    Modulo 2 5 (16 * m * T 1 j.val) (head4 j.val) := by
  have h : 4 ∣ m := by omega
  obtain ⟨f⟩ := Frame.exists_frame h (by omega)
  obtain ⟨u, a, e⟩ := f.inverse hp
  obtain ⟨v, b, d⟩ := main_error f h (by omega) a e
  rw [f.wire h hp w e j, d, map_add, map_num _ 32, (sample_eqs hp j).2]
  have t : Modulo 2 5 (32 * sample j v) 0 := ⟨_, sample_regular j b, by norm_num⟩
  have z : Modulo 2 5 (4 * m * (shift j.val : ℝ)) (4 * m * shift j.val) := by
    simpa only [Int.cast_mul, Int.cast_natCast, Int.cast_ofNat] using
      Modulo.int 2 5 (4 * m * shift j.val)
  apply (((short_sample f h hp j).add t).add z).changeInt
  have k := low hm j
  unfold delta shift head4 initT
  norm_num
  split_ifs <;> omega

end Fault.Arithmetic.Q2.Four

/- The shorter cut is one-based, the transverse row is zero-based. -/
namespace Fault.Arithmetic.Q2.Four
open Cut
variable {m i : ℕ} {H V T : Columns}

theorem upper_plain (hm : 4 ∣ m) (hp : 16 ≤ m) (q : Quarter m H V T) (h : 1 ≤ i) (b : i ≤ m)
    (j : Fin m) (c : i % 2 = 1 ∨ j.val ≤ i + 1) :
    Plain (H 1 0 / T 1 0) (H i j.val / T i j.val) (V i j.val / T i j.val) := by
  by_cases v : 8 ∣ m
  · exact Eight.upper_plain v hp q h b j c
  by_cases g : Guard m i j.val
  · exact plain (by omega) q h b j g
  unfold Guard at g
  have a : j.val + 3 ≤ i := by omega
  have y : ¬diag i j.val := by unfold diag; omega
  have e : m % 8 = 4 := by omega
  have t := propagate q.t e hp
    (fun k hk => initial e (by omega) q.t ⟨k, hk⟩) i b j.val j.isLt
  have z : Z4 m i j.val % 32 ≠ 0 := by
    rw [Z4, if_neg (by omega), add_zero]
    rw [Z, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
      if_neg (by omega), rightSide, if_pos a]
    exact (above_key i j.val).1
  have v : Regular 2 (2^4 / (16 * m * T i j.val)) := t.regular.inv_bound
    (fun e => t.impossible e (by norm_num; omega))
  have w : Regular 2 ((m : ℝ) / 4) := by
    obtain ⟨k, e⟩ : 4 ∣ m := by omega
    rw [e]
    convert Regular.nat 2 k using 1
    push_cast; ring
  have p {F : ℝ} (e : Regular 2 F) : Modulo 2 2 (F / T i j.val) 0 := by
    refine ⟨_, (w.mul e).mul v, ?_⟩
    have mm : (m : ℝ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
    by_cases ht : T i j.val = 0
    · simp [ht]
    push_cast
    field_simp
    ring
  have u := easy_basic (by omega : 13 ≤ m) h b j (Kp_reg m) (plus_form (by omega) q.h b)
  have e := easy_basic (by omega : 13 ≤ m) h b j (Km_reg m) (minus_form (by omega) q.v b)
  exact .inl ⟨p (u.2.1 y), p (e.2.1 y)⟩

end Fault.Arithmetic.Q2.Four

namespace Fault.Grid
open Region Arithmetic Q2.Cut
variable {m d : ℕ} {f : Field m (m + 1)} {s u : Site m} {t : ℝ}

/-- An odd cut or a point in the diagonal band is protected, subject to the
single boundary exception in `Guard`. For sides divisible by eight the band
extends all the way to the top row. -/
def guardedCut (d : ℕ) (s : Site m) :=
  Guard d (shortCut s) s.j.val ∨ 4 ∣ d ∧ upperCut s

theorem guarded_plain (g : Green f) (h : m + 2 = 2 * d) (hd : 16 ≤ d) (p : guardedCut d s) :
    Plain (originRatio f) (radial f s) (axial f s) := by
  generalize hw : shortCut s = i
  have e := s.upper
  rw [Fin.lt_def, Fin.val_rev] at e
  have j : s.j.val < d := by omega
  unfold shortCut at hw
  rw [Fin.val_rev] at hw
  have a : 1 ≤ i := by omega
  have b : i ≤ d := by omega
  have z := g.quarter h (by omega)
  have cp : Plain (originRatio f)
      (wired f 1 1 i s.j.val / wired f 1 (-1) i s.j.val)
      (wired f (-1) (-1) i s.j.val / wired f 1 (-1) i s.j.val) := by
    unfold guardedCut upperCut shortCut at p
    rw [Fin.val_rev, hw] at p
    rcases p with p | ⟨ha, p⟩
    · exact Q2.Cut.plain (by omega) z a b ⟨_, j⟩ p
    exact Q2.Four.upper_plain ha hd z a b ⟨_, j⟩ p
  rcases (show i = s.i.val + 1 ∨ i = s.i.rev.val + 1 by rw [Fin.val_rev]; omega) with rfl|rfl
  · rwa [← (wired_coordinates f s).1, ← (wired_coordinates f s).2]
  let u : Site m := ⟨s.i.rev, s.j, s.upper⟩
  have er : radial f u = radial f s := by
    simp only [radial, X, Y, Z, u, bottom_rev, Fin.rev_rev]
    ring
  have ea : axial f u = -axial f s := by
    simp only [axial, X, Y, u, Fin.rev_rev]
    ring
  rw [← er, show axial f s = -axial f u by rw [ea, neg_neg],
      ← (wired_coordinates f u).1, ← (wired_coordinates f u).2]
  exact plain_flip cp

theorem guarded_exclude (h : m + 2 = 2 * d) (hd : 16 ≤ d) (p : guardedCut d s)
    (q : guardedCut d u) {r : Region} (hr : r ≠ south) (ht : 0 < t) :
    ¬Match3 (locate south s) (locate r u) t := by
  obtain ⟨f, g⟩ := green_exists m
  have a := guarded_plain g h hd p
  have b := guarded_plain g h hd q
  intro e
  cases r with
  | south => exact hr rfl
  | north => exact plain_along a b (g.along ht e).1 (g.along ht e).2
  | west => exact plain_across a b (g.across (.inl rfl) e)
  | east => exact plain_across a b (g.across (.inr rfl) e)

end Fault.Grid
