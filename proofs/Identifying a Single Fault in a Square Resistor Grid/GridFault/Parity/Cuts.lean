import GridFault.Parity.Classification

/-!
# Residues of cuts in the upper half
-/

noncomputable section

/- Division of a path trace by the half-side, valid also for odd half-sides. -/
namespace Fault.Arithmetic.Q2.Cut
open Polynomial Finset
variable {m : ℕ} {L : Op m} {x : Cen L}

theorem step (x : Cen L) (i r : ℕ) :
    jval x (i + 2) (r + 1) = jval x i (r + 1) + ((i + 1 : ℕ) : Cen L) * jval x (i + 1) r := by
  have e : P (X : (Cen L)[X]) (i + 2) = P X i + Q X (i + 1) := by
    rw [q_from_p, P2]; ring
  unfold jval J
  have add (p q : (Cen L)[X]) (k : ℕ) : derivative^[k] (p + q) = derivative^[k] p + derivative^[k] q := by
    induction k with
    | zero => rfl
    | succ k h => simp only [Function.iterate_succ_apply', h, derivative_add]
  rw [e, add, dQ, eval_add, nsmul_eq_mul, eval_mul, eval_natCast]
  rfl

theorem even_der (h : RC x) (i r : ℕ) :
    ∃ a, RC a ∧ jval x i (r + 2) = 2 * a := by
  induction r generalizing i with
  | zero =>
    obtain ⟨a, _, ha, _, g, _⟩ := (Tay.pTay h i).high
    exact ⟨_, ha, g⟩
  | succ r ih =>
    induction i using twoStep with
    | z => exact ⟨0, RC.zero, by simp [jval, J]⟩
    | s =>
      refine ⟨0, RC.zero, ?_⟩
      simp only [jval, J, P1, Function.iterate_succ_apply, derivative_one]
      simp
    | h i a _ =>
      obtain ⟨u, hu, e⟩ := a
      obtain ⟨v, hv, f⟩ := ih (i + 1)
      refine ⟨_, hu.add ((RC.nat (i + 1)).mul hv), ?_⟩
      rw [show r.succ + 2 = r + 2 + 1 by omega, step, e, f]
      ring

def coeff (x : Cen L) (n r : ℕ) : Cen L :=
  facI (Cen L) (r + 1) * jval x n r * (-4)^r

theorem tail_term (h : RC x) (n r : ℕ) :
    ∃ z, RC z ∧ coeff x n (r + 2) = 16 * z := by
  obtain ⟨u, hu, e⟩ := even_der h n r
  have w : algebraMap ℝ (Cen L) (γ (r + 2)) = 2^(r + 2) * facI (Cen L) (r + 2 + 1) := by
    rw [γ, div_eq_mul_inv, map_mul, map_pow, map_ofNat, facI]
  have t : coeff x n (r + 2) = (-2)^(r + 2) * castR (γ (r + 2)) * (2 * u) := by
    unfold coeff castR
    rw [e, w, show (-4 : Cen L) = (-2) * 2 by ring, mul_pow]
    ring
  cases r with
  | zero =>
    have b : Regular 2 ((1 : ℝ) / 3) := by
      simpa using (Regular.one 2).div_odd (r := 3) (by decide)
    refine ⟨_, (RC.real b).mul hu, ?_⟩
    have v : γ 2 = 2 * (1 / 3 : ℝ) := by norm_num [γ, Nat.factorial]
    rw [t, v, castR, map_mul, map_ofNat]
    unfold castR
    ring
  | succ r =>
    refine ⟨_, ((((RC.lit 2).neg.pow r).mul (RC.real (γ_reg (r.succ + 2)))).mul hu).neg, ?_⟩
    rw [t, show r.succ + 2 = r + 3 by omega, pow_add]
    ring

theorem deep (h : RC x) (n : ℕ) (hn : 2 ≤ n) :
    ∃ z, RC z ∧ Q (x - 4) n = Q x n - 4 * (n : Cen L) * (P x n - 2 * jval x n 1 + 16 * z) := by
  have tail (v : ℕ) : ∃ z, RC z ∧
      (∑ r ∈ range (v + 2), coeff x n r) = P x n - 2 * jval x n 1 + 16 * z := by
    induction v with
    | zero =>
      refine ⟨0, RC.zero, ?_⟩
      rw [zero_add, sum_range_succ, sum_range_one]
      have a : facI (Cen L) 1 = 1 := by simp [facI]
      have b : facI (Cen L) 2 * 2 = 1 := by simpa [Nat.factorial] using facI_eq (R := Cen L) 2
      simp only [coeff, a, jval_zero, one_mul, pow_zero, mul_one, pow_one]
      rw [show facI (Cen L) (1 + 1) * jval x n 1 * (-4) =
        -2 * jval x n 1 * (facI (Cen L) 2 * 2) by ring, b]
      ring
    | succ v ih =>
      obtain ⟨u, hu, d⟩ := ih
      obtain ⟨w, hw, e⟩ := tail_term h n v
      refine ⟨_, hu.add hw, ?_⟩
      rw [show v.succ + 2 = v + 2 + 1 by omega, sum_range_succ, d, e]
      ring
  obtain ⟨z, hz, e⟩ := tail (n - 2)
  rw [Nat.sub_add_cancel hn] at e
  refine ⟨z, hz, ?_⟩
  unfold coeff at e
  rw [sub_eq_add_neg, shiftQ, e]
  ring

/- Orthogonal path traces at the reflecting and sign-reversing endpoints. -/

abbrev k (m : ℕ) := Km m
abbrev l (m : ℕ) := P (k m) m
abbrev w (m : ℕ) := P (k m) (m - 1)
abbrev u (m : ℕ) := Q (k m) (m - 1)

theorem lreg (m) : RC (l m) := (Km_reg m).chebP _

theorem wreg (m) : RC (w m) := (Km_reg m).chebP _

theorem ureg (m) : RC (u m) := (Km_reg m).chebQ _

theorem backP (h : 1 ≤ m) {i : ℕ} (hi : i ≤ m) :
    u m * P (k m) (m - i) = Q (k m) i := by
  have a := p_back (k m) i (m - i)
  rw [Nat.sub_add_cancel hi, Km_zero h, zero_mul, sub_zero] at a
  apply twice_cancel
  calc
    _ = u m * (2 * P (k m) (m - i)) := by ring
    _ = u m * (Q (k m) i * l m) := by rw [← a]
    _ = u m * l m * Q (k m) i := by ring
    _ = _ := by rw [show u m * l m = 2 from Km_inv h]

theorem backQ (h : 1 ≤ m) {i : ℕ} (hi : i ≤ m) :
    u m * Q (k m) (m - i) = (4 - k m^2) * P (k m) i := by
  have a := q_back (k m) i (m - i)
  rw [Nat.sub_add_cancel hi, Km_zero h, mul_zero] at a
  apply twice_cancel
  calc
    _ = u m * (2 * Q (k m) (m - i)) := by ring
    _ = u m * l m * ((4 - k m^2) * P (k m) i) := by rw [← a]; unfold l; ring
    _ = _ := by rw [show u m * l m = 2 from Km_inv h]

theorem usq (h : 1 ≤ m) : u m^2 = 4 - k m^2 := by
  simpa only [P1, mul_one, pow_two] using backQ h (i := 1) h

theorem kl (h : 1 ≤ m) : k m * l m = 2 * w m := by
  have a := p_prev (k m) (m - 1)
  rw [Nat.sub_add_cancel h, Km_zero h, sub_zero] at a
  exact a.symm

theorem uw (h : 1 ≤ m) : u m * w m = k m := backP h (i := 1) h

theorem cancelU (h : 1 ≤ m) {a b : M m} (e : u m * a = u m * b) : a = b := by
  apply twice_cancel
  rw [← show u m * l m = 2 from Km_inv h, mul_comm (u m), mul_assoc, e, mul_assoc]

theorem wsq (h : 1 ≤ m) : w m^2 = l m^2 - 1 := by
  apply cancelU h
  apply cancelU h
  calc
    _ = (u m * w m)^2 := by ring
    _ = (u m * l m)^2 - u m^2 := by rw [uw h, usq h, show u m * l m = 2 from Km_inv h]; ring
    _ = _ := by ring

theorem first_der (h : 1 ≤ m) : u m * jval (k m) m 1 = l m * w m := by
  have a := jval_one (k m) m
  rw [Km_zero h, mul_zero, zero_sub] at a
  apply cancelU h
  calc
    _ = -(k m^2 - 4) * jval (k m) m 1 := by rw [← mul_assoc, ← sq, usq h]; ring
    _ = k m * l m := by rw [neg_mul, a, neg_neg]
    _ = _ := by rw [mul_left_comm (u m), uw h, mul_comm]

theorem mult (h : 1 ≤ m) (i : ℕ) :
    ∃ v, RC v ∧ l m * P (k m) i = (i : M m) * l m + 2 * v := by
  induction i using twoStep with
  | z => exact ⟨0, RC.zero, by simp⟩
  | s => exact ⟨0, RC.zero, by simp⟩
  | h i a _ =>
    obtain ⟨v, hv, e⟩ := a
    refine ⟨_, ((wreg m).mul ((Km_reg m).chebP (i + 1))).sub
        (hv.add ((RC.nat (i + 1)).mul (lreg m))), ?_⟩
    rw [P2, mul_sub, mul_left_comm (l m) (k m), e,
        ← mul_assoc (k m) (l m), kl h]
    push_cast
    ring

/- A regular inverse for the normalized trace at every half-side. -/

theorem pair (h : 1 ≤ m) :
    (∃ a, RC a ∧ l m + l m * w m - l m^2 = 2 * a) ∧
    (∃ b, RC b ∧ l m^2 * w m = 2 * b) := by
  obtain ⟨a, ha, e⟩ := mult h m
  obtain ⟨b, hb, f⟩ := mult h (m - 1)
  change l m * l m = _ at e
  change l m * w m = ((m - 1 : ℕ) : M m) * l m + 2 * b at f
  rw [Nat.cast_sub h, Nat.cast_one] at f
  constructor
  · refine ⟨_, hb.sub ha, ?_⟩
    rw [sq, e, f]; ring
  rcases (show m = 2 * (m / 2) ∨ m = 2 * (m / 2) + 1 by omega) with g|g
  · have d : (m : M m) = 2 * ((m / 2 : ℕ) : M m) := by simpa using congrArg (fun n : ℕ => (n : M m)) g
    refine ⟨_, (((RC.nat (m / 2)).mul (lreg m)).add ha).mul (wreg m), ?_⟩
    rw [sq, e, d]; ring
  have d : (m : M m) = 2 * ((m / 2 : ℕ) : M m) + 1 := by simpa using congrArg (fun n : ℕ => (n : M m)) g
  refine ⟨_, (lreg m).mul (((RC.nat (m / 2)).mul (lreg m)).add hb), ?_⟩
  rw [sq, mul_assoc, f, d]; ring

abbrev gate (m : ℕ) := 1 - l m * w m
abbrev lead (m : ℕ) := k m * (2 - k m) + 4 * l m

theorem gate_inv (h : 1 ≤ m) : IU (gate m) := by
  obtain ⟨b, hb, e⟩ := (pair h).2
  obtain ⟨y, hy, g⟩ := (hb.mul (wreg m)).neg.unit
  refine ⟨_, (RC.one.add ((lreg m).mul (wreg m))).mul hy, ?_⟩
  have z : gate m * (1 + l m * w m) = 1 + 2*-(b * w m) := by
    calc
      _ = 1 - (l m^2 * w m) * w m := by unfold gate; ring
      _ = _ := by rw [e]; ring
  rw [← mul_assoc, z, g]

theorem leadreg (m) : RC (lead m) :=
  ((Km_reg m).mul ((RC.lit 2).sub (Km_reg m))).add ((RC.lit 4).mul (lreg m))

theorem lead_mul (h : 1 ≤ m) :
    ∃ a, RC a ∧ gate m * lead m = 4 - k m^2 + 8 * a := by
  obtain ⟨⟨a, ha, e⟩, ⟨b, hb, f⟩⟩ := pair h
  refine ⟨_, ha.sub hb, ?_⟩
  calc
    _ = k m * (2 - k m) + 4 * l m-
        ((k m * l m) * w m * (2 - k m) + 4 * (l m^2 * w m)) := by unfold gate lead; ring
    _ = k m * (2 - k m) + 4 * l m-
        (2 * (l m^2 - 1) * (2 - k m) + 4 * (l m^2 * w m)) := by
        rw [kl h, ← wsq h, show 2 * w m * w m = 2 * w m^2 by ring]
    _ = 4 - k m^2 + 4 * (l m - (l m)^2) + 2 * (k m * l m) * l m - 4 * (l m^2 * w m) := by ring
    _ = 4 - k m^2 + 4 * (l m + l m * w m - l m^2) - 4 * (l m^2 * w m) := by rw [kl h]; ring
    _ = _ := by rw [e, f]; ring

theorem normalized (h : 2 ≤ m) :
    ∃ d y, RC d ∧ RC y ∧ (gate m + 8 * d) * y = 1 ∧
      u m * Q (k m - 4) m = -8 * (m : M m) * (gate m + 8 * d) := by
  have a : 1 ≤ m := by omega
  obtain ⟨v, hv, b⟩ := deep (Km_reg m) m h
  obtain ⟨z, hz, g⟩ := gate_inv a
  let d := u m * v
  have hd : RC d := (ureg m).mul hv
  obtain ⟨r, hr, q⟩ := (((RC.lit 4).mul hd).mul hz).unit
  refine ⟨d, _, hd, hz.mul hr, ?_, ?_⟩
  · rw [← mul_assoc, add_mul, g]
    convert q using 1
    ring
  calc
    _ = -4 * (m : M m) * (u m * l m - 2 * (u m * jval (k m) m 1) + 16 * d) := by
      rw [b, Km_zero a]; unfold d l k; ring
    _ = _ := by rw [first_der a, show u m * l m = 2 from Km_inv a]; unfold gate; ring

end Fault.Arithmetic.Q2.Cut

/- The eightfold residue of the antisymmetric trace column. -/
namespace Fault.Arithmetic.Q2.Cut
open Polynomial Finset
variable {m : ℕ} {L : Op m} {x : Cen L}

variable {i : ℕ} {F : Columns}

abbrev test (m i : ℕ) := lead m * P (k m) i - 4 * ((m - i : ℕ) : M m) * Q (k m) i

theorem treg (m i : ℕ) : RC (test m i) :=
  ((leadreg m).mul ((Km_reg m).chebP i)).sub
    (((RC.lit 4).mul (RC.nat (m - i))).mul ((Km_reg m).chebQ i))

theorem gate_q (hp : 1 ≤ m) (hi : i ≤ m) :
    ∃ z, RC z ∧ gate m * test m i = u m * Q (k m - 4) (m - i) + 8 * z := by
  obtain ⟨a, ha, b⟩ := lead_mul hp
  obtain ⟨r, hr, g⟩ := q_deep (Km_reg m) (m - i)
  have v : l m * Q (k m) i = 2 * P (k m) (m - i) := by
    rw [← backP hp hi, ← mul_assoc, mul_comm (l m), show u m * l m = 2 from Km_inv hp]
  refine ⟨_, ((ha.mul ((Km_reg m).chebP i)).add
    (((RC.nat (m - i)).mul (wreg m)).mul ((Km_reg m).chebP (m - i)))).sub
      ((ureg m).mul (((RC.nat (m - i)).mul (jval_reg (Km_reg m) (m - i))).add
        ((RC.lit 8).mul hr))), ?_⟩
  calc
    _ = (gate m * lead m) * P (k m) i - 4 * ((m - i : ℕ) : M m) * (Q (k m) i - w m * (l m * Q (k m) i)) := by
      unfold test gate; ring
    _ = (4 - k m^2) * P (k m) i - 4 * ((m - i : ℕ) : M m) * (u m * P (k m) (m - i))+
        8 * (a * P (k m) i + ((m - i : ℕ) : M m) * w m * P (k m) (m - i)) := by
      rw [b, v, backP hp hi]; ring
    _ = _ := by rw [← backQ hp hi, g]; unfold k; ring

theorem trace_res (hp : 2 ≤ m) (hi : i ≤ m) : ∃ v, RC v ∧
    Q (k m - 4) m * (test m i + 8 * v) = -8 * (m : M m) * Q (k m - 4) (m - i) := by
  obtain ⟨d, y, hd, hy, g, f⟩ := normalized hp
  obtain ⟨z, hz, t⟩ := gate_q (by omega) hi
  refine ⟨_, (hy.mul (hz.add (hd.mul (treg m i)))).neg, cancelU (by omega) ?_⟩
  calc
    _ = (u m * Q (k m - 4) m) * (test m i - 8 * (y * (z + d * test m i))) := by ring
    _ = -8 * (m : M m) * (gate m * test m i + 8 * (d * test m i)-
         8 * ((gate m + 8 * d) * y) * (z + d * test m i)) := by rw [f]; ring
    _ = _ := by rw [g, t]; ring

theorem trace_cancel (hp : 2 ≤ m) : Canc (Q (k m - 4) m) := by
  obtain ⟨d, y, _, _, g, f⟩ := normalized hp
  have a : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  apply canc_scalar (y := y * u m) (a := -8 * m) (by linarith)
  rw [mul_assoc, f, castR, map_mul, map_neg, map_ofNat, map_natCast]
  calc
    _ = -8 * (m : M m) * ((gate m + 8 * d) * y) := by ring
    _ = _ := by rw [g, mul_one]

/- Uniform regularity for the two mixed-parity corner fields. -/

theorem sign_sq (m : ℕ) : ((-1 : Cen L)^m)^2 = 1 := by
  rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]

theorem plus (hp : 1 ≤ m) : ∃ y, RC y ∧ y * Q (A m 1) m = 2 := by
  obtain ⟨r, hr, e, g⟩ := Kp_reflection hp
  obtain ⟨a, ha, d⟩ := q_shift (Kp_reg m) m
  obtain ⟨b, hb, v⟩ := (hr.mul ha).unit
  refine ⟨_, ((RC.one.neg.pow m).mul hr).mul hb, ?_⟩
  rw [show A m 1 = -(Kp m - 4) by unfold A; ring, Qneg, d, e]
  calc
    _ = 2 * ((-1 : Mp m)^m)^2 * (r^2 + 2 * (r * a)) * b := by ring
    _ = _ := by rw [g, sign_sq, mul_assoc, v]; ring

theorem delta (hp : 1 ≤ m) :
    ∃ z, RC z ∧ ((A m 1)^2 - 4) * P (A m 1) m = 8 * z := by
  obtain ⟨r, hr, e, _⟩ := Kp_reflection hp
  obtain ⟨u, hu, h⟩ := p_shift (Kp_reg m) m
  let x := Kp m
  have hx : RC x := Kp_reg _
  let v := ((x - 4)^2 - 4) * u + (2 * x - 4) * jval x m 1 + P x m
  have hv : RC v := ((((hx.sub (RC.lit 4)).pow 2).sub (RC.lit 4)).mul hu).add
    ((((RC.lit 2).mul hx).sub (RC.lit 4)).mul (jval_reg hx m)) |>.add (hx.chebP m)
  refine ⟨_, (RC.one.neg.pow m).mul ((((RC.nat m).mul hr).add
    (hx.chebP m)).sub ((RC.lit 2).mul hv)), ?_⟩
  rw [show A m 1 = -(Kp m - 4) by unfold A; ring, Pneg, h]
  calc
    _ = (-1 : Mp m)^m * (-((x^2 - 4) * P x m) + 4 * ((x^2 - 4) * jval x m 1 + 2 * (x * P x m)) - 16 * v) := by
      unfold v x; ring
    _ = _ := by rw [Kp_zero hp, jval_one, e, Kp_times]; ring

theorem plus_form (hp : 1 ≤ m) (w : Wire m 1 1 F) (hi : i ≤ m) :
    ∃ z, RC z ∧ (4 : ℝ) • col m F i =
      act (Q (A m 1) i - P (A m 1) i * (4 * z)) (pulse m 0) := by
  obtain ⟨p, hp', h⟩ := delta hp
  obtain ⟨y, hy, e⟩ := plus hp
  have c : Canc (Q (A m 1) m) :=
    canc_scalar (a := 2) (y := y) (by norm_num) (by rw [castR, map_ofNat]; exact e)
  have d : Q (A m 1) m * (4 * (y * p)) = castR 1 * ((A m 1)^2 - 4) * P (A m 1) m := by
    rw [castR, map_one, one_mul, h]
    calc
      _ = 4 * (y * Q (A m 1) m) * p := by ring
      _ = _ := by rw [e]; ring
  refine ⟨_, hy.mul hp', ?_⟩
  simpa only [castR, map_one, one_mul, mul_one] using solveQ w hi _ 1 c d

theorem minus (hp : 1 ≤ m) : ∃ y, RC y ∧ y * P (Km m - 4) m = 2 := by
  obtain ⟨a, ha, e⟩ := (Tay.pTay (Km_reg m) m).basic
  rw [evalP, evalP] at e
  obtain ⟨b, hb, u⟩ := (((Km_reg m).chebQ (m - 1)).mul ha).unit
  refine ⟨_, ((Km_reg m).chebQ (m - 1)).mul hb, ?_⟩
  rw [e]
  calc
    _ = (Q (Km m) (m - 1) * P (Km m) m + 4 * (Q (Km m) (m - 1) * a)) * b := by ring
    _ = 2 * ((1 + 2 * (Q (Km m) (m - 1) * a)) * b) := by rw [Km_inv hp]; ring
    _ = _ := by rw [u, mul_one]

theorem minus_form (hp : 1 ≤ m) (w : Wire m (-1) (-1) F) (hi : i ≤ m) :
    ∃ z, RC z ∧ (4 : ℝ) • col m F i =
      act (Q (A m (-1)) i - P (A m (-1)) i * (4 * z)) (pulse m 0) := by
  obtain ⟨y, hy, e⟩ := minus hp
  have a : A m (-1) = -(Km m - 4) := by unfold A; ring
  have c : Canc (P (A m (-1)) m) := by
    apply canc_scalar (a := 2) (y := -(-1)^m * y) (by norm_num)
    rw [a, Pneg, castR, map_ofNat]
    calc
      _ = ((-1 : M m)^m)^2 * (y * P (Km m - 4) m) := by ring
      _ = _ := by rw [sign_sq, e, one_mul]
  obtain ⟨r, hr, g⟩ := q_deep (Km_reg m) m
  obtain ⟨b, hb, u⟩ := (Tay.pTay (Km_reg m) m).basic
  rw [evalP, evalP] at u
  let v := 2 * (m : M m) * b + (m : M m) * jval (Km m) m 1 + 8 * r
  have hv : RC v := ((((RC.lit 2).mul (RC.nat m)).mul hb).add
    ((RC.nat m).mul (jval_reg (Km_reg m) m))).add ((RC.lit 8).mul hr)
  refine ⟨_, (RC.nat m).sub (hy.mul hv), solveP w hi _ c ?_⟩
  rw [a, Pneg, Qneg, g, Km_zero hp]
  calc
    _ = (-1 : M m)^m * (-4 * (m : M m) * P (Km m - 4) m + 4 * (y * P (Km m - 4) m) * v) := by ring
    _ = _ := by rw [e, u]; unfold v; ring

/- Translate the uniform trace congruence back into the physical columns. -/

theorem sign_q (w : Wire m 1 (-1) F) (hi : i ≤ m) :
    (2 * (-1 : ℝ)^i) • act (Q (k m - 4) m) (col m F i) =
      act (Q (k m - 4) (m - i)) (pulse m 0) := by
  have a := wireQ w hi
  have b : ((-1 : ℝ)^(m - i))^2 = 1 := by rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
  have g (n : ℕ) (v : Vec m) : act (Q (A m (-1)) n) v =
      (-1 : ℝ)^n • act (Q (k m - 4) n) v := by
    rw [show A m (-1) = -(k m - 4) by unfold A k; ring, Qneg, act_mul,
      ← act_real, castR, map_pow, map_neg, map_one]
  rw [g, g] at a
  have p := congrArg (fun v : Vec m => (-1 : ℝ)^(m - i) • v) a
  simp only [smul_smul] at p
  rw [← sq, b, one_smul, show (-1 : ℝ)^(m - i) * (2 * (-1 : ℝ)^m) = 2 * (-1 : ℝ)^i by
    have r : (-1 : ℝ)^m = (-1 : ℝ)^(m - i) * (-1 : ℝ)^i := by rw [← pow_add, Nat.sub_add_cancel hi]
    rw [r, show ∀ a b : ℝ, a * (2 * (a * b)) = 2 * a^2 * b by intros; ring, b]; ring] at p
  exact p

abbrev predicted (m i : ℕ) :=
    k m * ((2 - k m) * P (k m) i) + 4 * (i : M m) * l m - 4 * ((m - i : ℕ) : M m) * Q (k m) i

theorem scaled (w : Wire m 1 (-1) F) (hp : 2 ≤ m) (hi : i ≤ m) :
    ∃ v, RC v ∧ (-(-1 : ℝ)^i * (16 * m)) • col m F i =
      act (predicted m i + 8 * v) (pulse m 0) := by
  obtain ⟨z, hz, d⟩ := trace_res hp hi
  obtain ⟨v, hv, e⟩ := mult (show 1 ≤ m by omega) i
  refine ⟨_, hv.add hz, trace_cancel hp ?_⟩
  have g : predicted m i + 8 * (v + z) = test m i + 8 * z := by
    unfold test lead predicted
    rw [add_mul, mul_assoc 4 (l m), e]
    ring
  rw [g, ← act_mul, d, act_mul, act_mul, act_neg, act_num 8, act_nat, ← sign_q w hi,
      act_scale_v, smul_smul, smul_smul, ← neg_smul]
  congr 1
  ring

theorem record (w : Wire m 1 (-1) F) (hp : 2 ≤ m) (hi : i ≤ m) (j : Fin m) :
    ∃ a : ℝ, Regular 2 a ∧ -(-1 : ℝ)^i * (16 * m) * F i j.val =
    act (predicted m i) (pulse m 0) j + 8 * a := by
  obtain ⟨z, hz, g⟩ := scaled w hp hi
  have e := congrFun g j
  rw [Pi.smul_apply, smul_eq_mul, act_add, act_mul, act_num 8, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul] at e
  exact ⟨_, hz.ap (pulse_reg m 0) j, e⟩

/- A single explicit formula in all four strips and beyond at every half-side. -/

def jump (m i j : ℕ) : ℤ :=
  if j + 1 = i then (if i = m then 2 else 1) else if j = i then -1 else 0

def face (m i j : ℕ) : ℤ := if i < m ∧ (j + 1 = i ∨ j = i) then 1 else 0

def band (m i j : ℕ) : ℤ :=
  jump m i (j - 1) + (if j + 1 < m then jump m i (j + 1) else -jump m i j)

def code (m i j : ℕ) : ℤ :=
  band m i j + 4 * i - 4 * ((m - i : ℕ) : ℤ) * face m i j

theorem jump_eval (h : 1 ≤ i) (hi : i ≤ m) (j : Fin m) :
    act ((2 - k m) * P (k m) i) (pulse m 0) j = (jump m i j.val : ℝ) := by
  rcases hi.eq_or_lt with rfl|a
  · have b : act ((2 - k i) * P (k i) i) (pulse i 0) = (2 : ℝ) • pulse i (i - 1) := by
      have e := last_block i (-1)
      rw [act_mul, P_head _ _ le_rfl, act_sub, act_two, act_base]
      rw [show (1 : ℝ)+ -1 = 0 by norm_num, zero_smul, sub_eq_zero] at e
      rw [e, ← smul_sub, show block i i - block i (i - 1) = pulse i (i - 1) by
        simpa only [Nat.sub_add_cancel h] using block_diff i (i - 1)]
    rw [b, Pi.smul_apply, smul_eq_mul]
    unfold pulse jump
    split_ifs <;> first | omega | norm_num
  rw [delta_head _ h a, Pi.sub_apply]
  unfold jump pulse
  split_ifs <;> first | omega | norm_num

theorem face_eval (h : 1 ≤ i) (hi : i ≤ m) (j : Fin m) :
    act (Q (k m) i) (pulse m 0) j = (face m i j.val : ℝ) := by
  rcases hi.eq_or_lt with rfl|a
  · rw [Km_zero h, act_zero]
    simp [face]
  rw [Q_face _ h a]
  unfold face diag
  split_ifs <;> first | omega | norm_num

theorem band_eval (h : 1 ≤ i) (hi : i ≤ m) (j : Fin m) :
    act (k m * ((2 - k m) * P (k m) i)) (pulse m 0) j = (band m i j.val : ℝ) := by
  rw [act_mul, act_base]
  let v := act ((2 - k m) * P (k m) i) (pulse m 0)
  change v (left j) + (if p : j.val + 1 < m then v ⟨j.val + 1, p⟩ else -1 * v j) = _
  unfold band v
  split <;> simp [jump_eval h hi, left, *]

theorem formula (w : Wire m 1 (-1) F) (hp : 2 ≤ m) (h : 1 ≤ i) (hi : i ≤ m) (j : Fin m) :
    Modulo 2 3 (-(-1 : ℝ)^i * (16 * m) * F i j.val) (code m i j.val) := by
  obtain ⟨a, ha, e⟩ := record w hp hi j
  refine ⟨a, ha, ?_⟩
  rw [e, predicted, act_sub, act_add, Pi.sub_apply, Pi.add_apply, band_eval h hi,
      act_mul, act_mul, act_four, act_nat, P_head _ _ le_rfl, act_mul, act_mul, act_four, act_nat,
      Pi.smul_apply, Pi.smul_apply, Pi.smul_apply, Pi.smul_apply, face_eval h hi]
  unfold code block
  simp only [smul_eq_mul, if_pos j.isLt, Int.cast_sub, Int.cast_add, Int.cast_mul,
    Int.cast_natCast, Int.cast_ofNat]
  ring

end Fault.Arithmetic.Q2.Cut

/- Every odd cut and the four adjacent diagonals are detected, with one endpoint isolated separately. -/
namespace Fault.Arithmetic.Q2.Cut
open Polynomial Finset
variable {m : ℕ} {L : Op m} {x : Cen L}

variable {i j : ℕ}

def Guard (m i j : ℕ) := i % 2 = 1 ∨
    (i ≤ j + 2 ∧ j ≤ i + 1 ∧ ¬(i + 1 = m ∧ j = i ∧ m % 2 = 1))

theorem off_code (hm : 3 ≤ m) (hi : 1 ≤ i) (b : i ≤ m) (hj : j < m)
    (d : ¬diag i j) (g : Guard m i j) : ¬(2 : ℤ)^3 ∣ code m i j := by
  have t : face m i j = 0 := by unfold face diag at *; split <;> omega
  unfold code
  rw [t, mul_zero, sub_zero]
  norm_num
  unfold diag at d
  unfold Guard at g
  rcases (show j + 2 = i ∨ j = i + 1 ∨ (j + 2 < i ∨ i + 1 < j) by omega) with a|a|a
  · have e : band m i j = if i = m then 2 else 1 := by
      unfold band jump
      split_ifs <;> omega
    rw [e]
    split <;> omega
  · have e : band m i j = -1 := by
      unfold band jump
      split_ifs <;> omega
    rw [e]; omega
  have e : band m i j = 0 := by
    unfold band jump
    split_ifs <;> omega
  rw [e]; omega

theorem diag_code (hm : 3 ≤ m) (hi : 1 ≤ i) (b : i ≤ m) (hj : j < m)
    (d : diag i j) (c : ¬(i = 1 ∧ j = 0)) (g : Guard m i j) :
    (¬(2 : ℤ) ∣ code m i j) ∨ (¬(2 : ℤ)^2 ∣ code m i j) ∧ (i = m ∨ 2 ∣ m) := by
  have f : band m i j = -1 ∨ band m i j = 1 ∨
      (band m i j = 2 ∨ band m i j = -2) ∧ (i = m ∨ 2 ∣ m) := by
    unfold Guard at g
    unfold diag at d
    unfold band jump
    split_ifs <;> omega
  unfold code
  rw [mul_assoc (4 : ℤ) _ (face m i j)]
  generalize ((m - i : ℕ) : ℤ) * face m i j = y
  norm_num
  omega

end Fault.Arithmetic.Q2.Cut

/- At the last reflected cut both mixed fields have at worst a factor of two in their denominators. -/
namespace Fault.Arithmetic.Q2.Cut
open Polynomial Finset
variable {m : ℕ} {L : Op m} {x : Cen L}

variable {i : ℕ} {F : Columns} {σ : ℝ}

theorem last_reg (hp : 1 ≤ m) (j : Fin m) (h : RC (K m σ))
    (s : σ = 1 ∨ σ = -1)
    (g : ∃ z, RC z ∧ (4 : ℝ) • col m F m =
        act (Q (A m σ) m - P (A m σ) m * (4 * z)) (pulse m 0)) :
    Regular 2 (2 * F m j.val) := by
  have hA := (RC.lit 4).sub h
  obtain ⟨z, hz, e⟩ := g
  have hA := (RC.lit 4).sub h
  obtain ⟨u, hu, d⟩ := q_shift h m
  have k : Q (A m σ) m - P (A m σ) m * (4 * z) =
      (-1)^m * Q (K m σ) m + 4 * ((-1)^m * u - P (A m σ) m * z) := by
    have f : Q (A m σ) m = (-1)^m * (Q (K m σ) m + 4 * u) := by
      rw [show A m σ = -(K m σ - 4) by unfold A; ring, Qneg, d]
    rw [f]; ring
  let v := act ((-1)^m * u - P (A m σ) m * z) (pulse m 0)
  have hv : RV v := ((((RC.one.neg.pow m).mul hu).sub ((hA.chebP m).mul hz))).ap
    (pulse_reg _ _)
  have y := congrFun e j
  rw [k, act_add, act_mul, act_mul, act_four, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Pi.smul_apply, smul_eq_mul] at y
  change 4 * F m j.val =
    act ((-1)^m) (act (Q (K m σ) m) (pulse m 0)) j + 4 * v j at y
  have a : (-1 : Cen (path m σ))^m = castR ((-1 : ℝ)^m) := by
    rw [castR, map_pow, map_neg, map_one]
  rw [a, act_real, Pi.smul_apply, smul_eq_mul, Q_last σ hp,
    Pi.smul_apply, smul_eq_mul] at y
  rcases s with rfl|rfl
  · rw [show 2 * F m j.val = (-1 : ℝ)^m * pulse m (m - 1) j + 2 * v j by linarith]
    exact (((Regular.one 2).neg.pow m).mul (pulse_reg m (m - 1) j)).add (regular2.mul (hv j))
  · rw [show 2 * F m j.val = 2 * v j by linarith]
    exact regular2.mul (hv j)

theorem absorb {b : ℕ} {r : ℤ} {T F : ℝ} (h : 1 ≤ m) (hb : b ≤ 2)
    (f : Regular 2 (4 * (m : ℝ) * F / 2^b))
    (z : Modulo 2 3 (-(-1 : ℝ)^i * (16 * m) * T) r) (a : ¬(2 : ℤ)^(b + 1) ∣ r) :
    Modulo 2 2 (F / T) 0 := by
  let d := -(-1 : ℝ)^i * (16 * m) * T
  have r' : Regular 2 (2^b / d) := by
    apply z.regular.inv_bound
    intro t
    exact a (by simpa using (z.weaken (by omega : b + 1 ≤ 3)).unique t)
  have v := ((Regular.one 2).neg.pow i).neg.mul (f.mul r')
  refine ⟨_, v, ?_⟩
  have mm : (m : ℝ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
  by_cases u : T = 0
  · simp [d, u]
  unfold d
  push_cast
  field_simp
  ring

end Fault.Arithmetic.Q2.Cut

/- Both mixed fields vanish relative to T modulo four on the protected sites, except at the ordinary
corner. -/
namespace Fault.Arithmetic.Q2.Cut
open Polynomial Finset
variable {m : ℕ} {L : Op m} {x : Cen L}

variable {i : ℕ} {H V T : Columns} {a b : ℝ}

theorem clean (hp : 13 ≤ m) (h : 1 ≤ i) (b : i ≤ m) (j : Fin m)
    (g : Guard m i j.val) (c : ¬(i = 1 ∧ j.val = 0))
    (w : Wire m 1 (-1) T) (e : Regular 2 (4 * a))
    (d : ¬diag i j.val → Regular 2 a) (z : i = m → Regular 2 (2 * a)) :
    Modulo 2 2 (a / T i j.val) 0 := by
  have r := formula w (by omega) h b j
  by_cases t : diag i j.val
  · rcases diag_code (by omega) h b j.isLt t c g with q|⟨q, u⟩
    · apply absorb (b := 0) (by omega) (by decide) _ r (by simpa using q)
      convert (Regular.nat 2 m).mul e using 1
      ring
    apply absorb (b := 1) (by omega) (by decide) _ r q
    rcases u with f|⟨n, f⟩
    · convert (Regular.nat 2 m).mul (z f) using 1
      ring
    convert (Regular.nat 2 n).mul e using 1
    have y : (m : ℝ) = 2 * n := by exact_mod_cast f
    rw [y]
    ring
  apply absorb (b := 2) (by omega) (by decide) _ r (off_code (by omega) h b j.isLt t g)
  convert (Regular.nat 2 m).mul (d t) using 1
  ring

theorem plain (hp : 13 ≤ m) (q : Quarter m H V T) (h : 1 ≤ i) (b : i ≤ m)
    (j : Fin m) (g : Guard m i j.val) :
    Plain (H 1 0 / T 1 0) (H i j.val / T i j.val) (V i j.val / T i j.val) := by
  have u := easy_basic hp h b j (Kp_reg m) (plus_form (by omega) q.h b)
  have v := easy_basic hp h b j (Km_reg m) (minus_form (by omega) q.v b)
  by_cases a : i = 1 ∧ j.val = 0
  · obtain ⟨p, f⟩ := a
    have r := u.2.2 p f
    have s := v.2.2 p f
    rw [p, f] at r s ⊢
    rcases cornerDossier q r s with t|t
    · exact t.1
    exact (by have := t.2; omega)
  left
  constructor
  · apply clean hp h b j g a q.t u.1 u.2.1
    rintro rfl
    exact last_reg (by omega) j (Kp_reg _) (.inl rfl) (plus_form (by omega) q.h le_rfl)
  · apply clean hp h b j g a q.t v.1 v.2.1
    rintro rfl
    exact last_reg (by omega) j (Km_reg _) (.inr rfl) (minus_form (by omega) q.v le_rfl)

end Fault.Arithmetic.Q2.Cut
