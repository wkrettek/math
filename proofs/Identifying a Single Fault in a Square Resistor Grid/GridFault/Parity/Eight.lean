import GridFault.Parity.Cuts
import GridFault.Parity.Selection

/-!
# A stronger restriction for sides divisible by sixteen
-/

noncomputable section

namespace Fault.Arithmetic.Q2
variable {m i : ℕ} {f : Frame m} {F : Columns}

namespace Frame
variable (f : Frame m)

theorem pa8 (hm : 8 ∣ m) (hp : 13 ≤ m) :
    P (A m (-1)) m = -(P (Km m) m) * f.d := by
  rw [show A m (-1) = -(Km m - 4) by unfold A; ring, Pneg, even_pow (by omega),
    f.P_shift (by omega)]
  ring

theorem qa8 (hm : 8 ∣ m) (hp : 13 ≤ m) :
    Q (A m (-1)) m = -4 * (m : M m) * P (Km m) m * f.e := by
  rw [show A m (-1) = -(Km m - 4) by unfold A; ring, Qneg, even_pow (by omega),
    f.Q_shift (by omega), one_mul]

end Frame
namespace Tr
variable (q : Tr f)
include q

theorem cancQ8 (hm : 8 ∣ m) (hp : 13 ≤ m) : Canc (Q (A m (-1)) m) := by
  apply canc_scalar (y := Q (Km m) (m - 1) * q.ei) (a := -8 * (m : ℝ)) (by
    have : 0 < m := by omega
    exact mul_ne_zero (by norm_num) (by positivity))
  rw [f.qa8 hm hp]
  calc
    _ = -4 * (m : M m) * (Q (Km m) (m - 1) * P (Km m) m) * (f.e * q.ei) := by ring
    _ = _ := by
      rw [Km_inv (by omega), q.ee, mul_one, castR, map_mul, map_neg, map_ofNat, map_natCast]
      ring

theorem wireG8 (hm : 8 ∣ m) (hp : 13 ≤ m) (w : Wire m 1 (-1) F) (hi : i ≤ m) :
    (4 * (m : ℝ)) • col m F i =
      act ((m : M m) * Q (A m (-1)) i + P (A m (-1)) i * (Frame.z^2 * q.L)) (pulse m 0) := by
  have e : Q (A m (-1)) m* -(Frame.z^2 * q.L) =
      castR (m : ℝ) * ((A m (-1))^2 - 4) * P (A m (-1)) m := by
    rw [f.pa8 hm hp, f.qa8 hm hp, L, f.delta_A, castR, map_natCast]
    calc
      _ = (m : M m) * (4 * Frame.z^2 * C f.t) * (-(P (Km m) m) * f.d) * (f.e * q.ei) := by ring
      _ = _ := by rw [q.ee, mul_one]
  have d := solveQ w hi _ _ (q.cancQ8 hm hp) e
  rw [castR, map_natCast, mul_neg, sub_neg_eq_add] at d
  exact d

end Tr
end Fault.Arithmetic.Q2

namespace Fault.Arithmetic.Q2.Eight

variable {m a : ℕ}

set_option maxHeartbeats 10000000 in
theorem check_head : ((List.range 8).all fun a =>
    (List.range 256).all fun l => if (l + 1) % 8 = 0 then
    ((U a (l + 1) + U a l - (if a = 0 then 2 else rhsU a (l + 1))) % 64 == 0)
    else true) = true := by decide +kernel

theorem u_head (ha : a < 8) (l : ℕ) (hm : (l + 1) % 8 = 0) :
    (U a (l + 1) + U a l - (if a = 0 then 2 else rhsU a (l + 1))) % 64 = 0 := by
  have h := List.all_eq_true.mp (List.all_eq_true.mp check_head a (List.mem_range.mpr ha))
    (l % 256) (List.mem_range.mpr (Nat.mod_lt _ (by decide)))
  have u := U_shift a l 0
  simp only [Nat.add_zero] at u
  rw [if_pos (by omega), beq_iff_eq] at h
  simp only [u, rhsU, U_shift] at h
  exact h

theorem modulus {r : ℤ} (h : r % 256 = 0) : r % 64 = 0 := by omega

theorem multiple64 {r : ℤ} (h : r % 64 = 0) :
    Regular 2 ((r : ℝ) / 64) := by
  obtain ⟨x, e⟩ := Int.dvd_of_emod_eq_zero h
  rw [e, Int.cast_mul, Int.cast_ofNat]
  convert Regular.int 2 x using 1; ring

theorem predicted_step (hm : 8 ∣ m) (hp : 13 ≤ m) (ha : a < 8) :
    ∃ v : Vec m, RV v ∧ act (Km m) (predicted m (a + 1)) =
      (2 : ℝ) • predicted m a + (64 : ℝ) • v := by
  refine ⟨fun j => ((act (Km m) (predicted m (a + 1))) j - 2 * predicted m a j) / 64, ?_, ?_⟩
  · intro j
    change Regular 2 ((predicted m (a + 1) (left j) +
      (if h : j.val + 1 < m then predicted m (a + 1) ⟨j.val + 1, h⟩ else
        (-1 : ℝ) * predicted m (a + 1) j) - 2 * predicted m a j) / 64)
    rw [predicted_succ, left]
    by_cases h : j.val = 0
    · rw [dif_pos (by omega), predicted_succ, predicted_head _ _ h]
      have h1 := u_head ha (m - 1) (by omega)
      rw [show m - 1 + 1 = m by omega] at h1
      have c := multiple64 h1
      simpa only [Int.cast_sub, Int.cast_add, h, Nat.zero_add, Nat.zero_sub, Nat.sub_zero] using c
    rw [predicted_rhs _ _ h]
    split
    · rw [predicted_succ]
      have c := multiple64 (modulus (U_data ha (m - (j.val + 1))).1)
      rw [show m - (j.val + 1) + 2 = m - (j.val - 1) by omega,
        show m - (j.val + 1) + 1 = m - j.val by omega, Int.cast_sub, Int.cast_add] at c
      exact c
    · rw [predicted_succ, neg_one_mul]
      change Regular 2 (((U a (m - (j.val - 1)) : ℝ) + -(U a (m - j.val) : ℝ) -
        (rhsU a (m - j.val) : ℝ)) / 64)
      rw [show m - (j.val - 1) = 2 by omega, show m - j.val = 1 by omega, ← sub_eq_add_neg]
      simpa only [Int.cast_sub] using multiple64 (modulus (U_end ha).1)
  · ext j
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring

theorem predicted_ok (f : Frame m) (hm : 8 ∣ m) (hp : 13 ≤ m) (ha : a ≤ 8) :
    ∃ v : Vec m, RV v ∧ act (f.t^a) (pulse m 0) = predicted m a + (32 : ℝ) • v := by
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

theorem moment (f : Frame m) (hm : 8 ∣ m) (hp : 13 ≤ m) (ha : a < 8) (j : Fin m) :
    Modulo 2 5 (act (f.t^(a + 1)) (pulse m 0) j) (U a (m - j.val)) := by
  obtain ⟨v, hv, e⟩ := predicted_ok f hm hp (a := a + 1) ha
  refine ⟨_, hv j, ?_⟩
  rw [e, Pi.add_apply, predicted_succ, Pi.smul_apply, smul_eq_mul]
  norm_num

theorem moment5 (f : Frame m) (hm : 8 ∣ m) (hp : 13 ≤ m) (ha : a < 8) (j : Fin m) :
    Modulo 2 5 (act (f.t^(a + 1)) (pulse m 0) j) (U a ((m - j.val) % 32)) := by
  apply ((moment f hm hp ha j).weaken (j := 5) (by decide)).changeInt
  exact Int.dvd_of_emod_eq_zero (U_data ha _).2.2

variable (f : Frame m)

theorem probe_sample (hm : 8 ∣ m) (hp : 13 ≤ m) (j : Fin m) :
    Probe f 5 j.val 5 (sample j) (fun a => U a ((m - j.val) % 32)) := by
  refine ⟨by decide, fun a ha => sample_z j ha,
    fun _ h => moment5 f hm hp (by omega) j, ?_⟩
  intro x h
  obtain ⟨v, hv, e⟩ := f.depth 5 (by decide)
  rw [e]
  rw [show (2 : M m)^5 = 32 by norm_num, mul_assoc, map_num _ 32]
  refine ⟨_, sample_regular j (hv.mul h.reg), ?_⟩
  norm_num

end Fault.Arithmetic.Q2.Eight

namespace Fault.Arithmetic.Q2.Eight
variable {m : ℕ} {f : Frame m}

theorem init_check (hm : 8 ∣ m) (j : Fin m) :
    (2 : ℤ)^6 ∣ corr j.val + 2 * (2 * lowL ((m - j.val) % 32)) - initT j.val := by
  have h := List.all_eq_true.mp lowL_check ((m - j.val) % 32)
    (List.mem_range.mpr (Nat.mod_lt _ (by decide)))
  rw [show (8 - (m - j.val) % 32 % 8) % 8 = j.val % 8 by omega,
    beq_iff_eq] at h
  unfold corr initT
  norm_num
  split_ifs <;> omega

theorem initial_main (q : Tr f) (hm : 8 ∣ m) (hp : 13 ≤ m) (j : Fin m) :
    Modulo 2 6 (sample j (Km m^2 * q.L)) (initT j.val) := by
  obtain ⟨u, hu, e⟩ := K2_err (q.apL (by omega) hp)
  have d := (probe_sample f hm hp j).low 5 0 rfl tailL
  have p : Modulo 2 4 (sample j (f.t * peval f.t tailL)) (lowL ((m - j.val) % 32)) := by
    simpa only [Nat.zero_add, pow_one] using d.weaken (by decide : 4 ≤ 5)
  have r := ((Modulo.int 2 6 (corr j.val)).add p.twice.twice).changeInt (init_check hm j)
  rw [show ∀ a : ℝ, 2 * (2 * a) = 4 * a by intro a; ring] at r
  have h : Modulo 2 6 (64 * sample j u) 0 := ⟨_, sample_regular j hu, by norm_num⟩
  rw [e, K2_peval f, map_add, map_add, corr_eq hp, map_num _ 4, map_num _ 64]
  simpa only [add_zero] using r.add h

theorem initial {m : ℕ} {f : Frame m} (q : Tr f) (hm : 8 ∣ m) (hp : 13 ≤ m)
    {T : Columns} (w : Wire m 1 (-1) T) (j : Fin m) :
    Modulo 2 5 (16 * m * T 1 j.val) (initT j.val) := by
  have d := congrFun (q.wireG8 hm hp w (i := 1) (by omega)) j
  rw [Q1, P1, one_mul, ← sample_eq, map_add,
    show (m : M m) = sc (m : ℝ) by unfold sc; rw [map_natCast], map_sc,
    Pi.smul_apply, smul_eq_mul] at d
  have e : sample j (Km m^2 * q.L) = 4 * sample j (Frame.z^2 * q.L) := by
    rw [Frame.xy, mul_pow, show (2 : M m)^2 = 4 by norm_num, mul_assoc, map_num _ 4]
  change 4 * (m : ℝ) * T 1 j.val = _ at d
  have a : 16 * m * T 1 j.val = sample j (Km m^2 * q.L) + 4 * m * sample j (A m (-1)) := by
    rw [e]; linarith
  have b : Modulo 2 5 (4 * m * sample j (A m (-1))) 0 := by
    have r := sample_regular j ((RC.lit 4).sub (Km_reg m))
    have m8 : Regular 2 ((m : ℝ) / 8) := by
      obtain ⟨d, he⟩ := hm
      rw [he]
      convert Regular.nat 2 d using 1
      push_cast; ring
    refine ⟨_, m8.mul r, ?_⟩
    norm_num; ring
  rw [a]
  simpa only [add_zero] using ((initial_main q hm hp j).weaken (by decide : 5 ≤ 6)).add b

end Fault.Arithmetic.Q2.Eight

/- The same packed table works at precision 32 on half-sides divisible by 8. -/
namespace Fault.Arithmetic.Q2.Eight

def checkStep (m i j : ℕ) : Bool :=
  if i = 0 then Z m 1 j == initT j else
  (Z m (i + 1) j + Z m (i - 1) j + Z m i (j - 1) +
    (if j + 1 < m then Z m i (j + 1) else 63 * Z m i j)) % 32 == 4 * Z m i j % 32

def checkGrid (m : ℕ) :=
  (List.range m).all fun i => (List.range m).all fun j => checkStep m i j

set_option maxHeartbeats 20000000

private theorem g8 : checkGrid 8 = true := by decide +kernel

private theorem g16 : checkGrid 16 = true := by decide +kernel

private theorem g24 : checkGrid 24 = true := by decide +kernel

private theorem g32 : checkGrid 32 = true := by decide +kernel

private theorem g40 : checkGrid 40 = true := by decide +kernel

private theorem g48 : checkGrid 48 = true := by decide +kernel

private theorem g56 : checkGrid 56 = true := by decide +kernel

private theorem g64 : checkGrid 64 = true := by decide +kernel

theorem small_step (m i j : ℕ) (hm : 8 ∣ m) (hm' : m ≤ 64) (hi : i < m) (hj : j < m) :
    checkStep m i j = true := by
  have h : checkGrid m = true := by
    rcases (show m = 8 ∨ m = 16 ∨ m = 24 ∨ m = 32 ∨ m = 40 ∨ m = 48 ∨ m = 56 ∨ m = 64 by omega) with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact g8
    · exact g16
    · exact g24
    · exact g32
    · exact g40
    · exact g48
    · exact g56
    · exact g64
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
    (hi : Shift c 3 i u) (hj : Shift c 3 j v) : Z m i j = Z n u v := by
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
  unfold Z
  simp only [show (i = 0) ↔ (u = 0) by omega,
      show (i = 1 ∧ j = 0) ↔ (u = 1 ∧ v = 0) by omega,
      show (i + 1 = m ∧ j + 1 = m) ↔ (u + 1 = n ∧ v + 1 = n) by omega,
      show (i = m ∧ j + 2 = m) ↔ (u = n ∧ v + 2 = n) by omega,
      show (i = m ∧ j + 1 = m) ↔ (u = n ∧ v + 1 = n) by omega, hr]

private theorem step_shift {m i j n u v c : ℕ}
    (hc : 4 ≤ c) (hm : c + 20 ≤ m) (hn : n + 16 = m)
    (hi : Shift c 4 i u) (hj : Shift c 4 j v) :
    checkStep m i j = checkStep n u v := by
  unfold Shift at hi hj
  have h {i j u v : ℕ} := z_shift (i := i) (j := j) (u := u) (v := v) hc hm hn
  have xi : Shift c 3 i u := by unfold Shift; omega
  have xj : Shift c 3 j v := by unfold Shift; omega
  have e : initT j = initT v := by
    unfold initT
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

theorem step_ok (m i j : ℕ) (hm : 8 ∣ m) (hi : i < m) (hj : j < m) :
    checkStep m i j = true := by
  induction m using Nat.strong_induction_on generalizing i j with
  | h m ih =>
    by_cases small : m ≤ 64
    · exact small_step m i j hm small hi hj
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
    apply ih (m - 16) (by omega) _ _ (by omega)
    · unfold Out at d; unfold shrink; split <;> omega
    · unfold Out at e; unfold shrink; split <;> omega

theorem propagate {m : ℕ} {T : Columns} (t : Wire m 1 (-1) T)
    (hm : 8 ∣ m) (hp : 16 ≤ m)
    (init : ∀ j, j < m → Modulo 2 5 (16 * m * T 1 j) (initT j)) :
    ∀ i, i ≤ m → ∀ j, j < m → Modulo 2 5 (16 * m * T i j) (Z m i j) := by
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    intro hi j hj
    by_cases z0 : i = 0
    · subst i
      rw [t.start j hj]
      have z : Z m 0 j = 0 := by simp [Z]
      rw [z]
      split
      · obtain ⟨d, rfl⟩ := hm
        refine ⟨_, (Regular.nat 2 2).mul (Regular.nat 2 d), ?_⟩
        norm_num; ring
      · simp; exact Modulo.zero 2 5
    by_cases z1 : i = 1
    · subst i
      have h := step_ok m 0 j hm (by omega) hj
      simp [checkStep] at h
      rw [h]
      exact init j hj
    obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero z0
    have h := step_ok m r j hm (by omega) hj
    simp only [checkStep, if_neg (by omega : r ≠ 0), beq_iff_eq] at h
    have v := ih r (by omega) (by omega)
    have up : Modulo 2 5
        (16 * m * (if j + 1 < m then T r (j + 1) else -1 * T r j))
        ((if j + 1 < m then Z m r (j + 1) else 63 * Z m r j : ℕ) : ℤ) := by
      split
      · exact v _ (by omega)
      · have b := (v j hj).neg
        rw [neg_one_mul, mul_neg]
        apply b.changeInt
        push_cast
        exact ⟨-2 * (Z m r j : ℤ), by ring⟩
    have f := ((((Modulo.int 2 5 4).mul (v j hj)).sub
      (ih (r - 1) (by omega) (by omega) j hj)).sub (v (j - 1) (by omega))).sub up
    have e := t.step r (by omega) (by omega) j hj
    rw [show T (r + 1) j = 4 * T r j - T (r - 1) j - T r (j - 1)-
        (if j + 1 < m then T r (j + 1) else -1 * T r j) by linarith]
    convert f.changeInt (s := (Z m (r + 1) j : ℤ)) ?_ using 1
    · by_cases hb : j + 1 < m <;> simp [hb] <;> ring
    · by_cases hb : j + 1 < m <;> simp [hb] at h ⊢ <;> omega

end Fault.Arithmetic.Q2.Eight

/- The shorter cut is one-based, the transverse row is zero-based. -/
namespace Fault.Arithmetic.Q2.Eight
open Cut
variable {m i : ℕ} {H V T : Columns}

theorem upper_plain (hm : 8 ∣ m) (hp : 16 ≤ m) (q : Quarter m H V T) (h : 1 ≤ i) (b : i ≤ m)
    (j : Fin m) (c : i % 2 = 1 ∨ j.val ≤ i + 1) :
    Plain (H 1 0 / T 1 0) (H i j.val / T i j.val) (V i j.val / T i j.val) := by
  by_cases g : Guard m i j.val
  · exact plain (by omega) q h b j g
  unfold Guard at g
  have a : j.val + 3 ≤ i := by omega
  have y : ¬diag i j.val := by unfold diag; omega
  obtain ⟨f⟩ := Frame.exists_frame (m := m) (by omega) (by omega)
  obtain ⟨r⟩ := f.transfer (by omega)
  have t := propagate q.t hm hp
    (fun k hk => initial r hm (by omega) q.t ⟨k, hk⟩) i b j.val j.isLt
  have z : Z m i j.val % 32 ≠ 0 := by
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

end Fault.Arithmetic.Q2.Eight

namespace Fault.Grid
open Region Arithmetic Q2.Cut
variable {m d : ℕ} {f : Field m (m + 1)} {s u : Site m} {t : ℝ}

def upperCut (s : Site m) := shortCut s % 2 = 1 ∨ s.j.val ≤ shortCut s + 1

end Fault.Grid
