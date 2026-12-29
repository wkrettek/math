import GridFault.Parity.Weights

/-!
# Normal forms for the four parity classes

The final theorem `classified` combines the initial values, the checked
periodic pattern for 16 m T modulo 64 and the lower-region estimates.
Here m is the half-side of the original even square.
-/

noncomputable section

/- Residues of 16 m T modulo 64. Each large integer contains sixty-four
   base-64 digits, one for each periodic case. -/
namespace Fault.Arithmetic.Q2

def digit (a k : ℕ) := a / 64 ^ k % 64

def above (i j : ℕ) := digit
  37056686848528048428982145531892715361204748588218869680686680273522783466087062155596599911587689193775065815289360
  (8 * (i % 8) + j % 8)

def below (i j : ℕ) := digit
  12668556107320333133882983987085385267763427440756864065297245539427513932474684768119618400637440841119686375505920
  (8 * (i % 8) + j % 8)

def strip (i d : ℕ) := digit
  26637839349398310971584011288192038545395869936862172263124937779324306096952918717434642726341664728650673788810359
  (4 * (i % 16) + d)

def rightSide (i j : ℕ) :=
  if j + 3 ≤ i then above i j else
  if i + 2 ≤ j then below i j else strip i (j + 2 - i)

def Z (m i j : ℕ) :=
  if i = 0 then 0 else if i = 1 ∧ j = 0 then 0 else
  if i + 1 = m ∧ j + 1 = m then 18 else if i = m ∧ j + 2 = m then 54 else
  if i = m ∧ j + 1 = m then 18 else rightSide i j

def initT (j : ℕ) := (digit 195442834131220 (j % 8) +
  (if j = 0 then 44 else if j = 1 then 5 else if j = 2 then 63 else 0)) % 64

def checkStep (m i j : ℕ) : Bool :=
  if i = 0 then Z m 1 j == initT j else
  (Z m (i + 1) j + Z m (i - 1) j + Z m i (j - 1) +
    (if j + 1 < m then Z m i (j + 1) else 63 * Z m i j)) % 64 == 4 * Z m i j % 64

def checkGrid (m : ℕ) :=
  (List.range m).all fun i => (List.range m).all fun j => checkStep m i j

set_option maxHeartbeats 20000000

private theorem g16 : checkGrid 16 = true := by decide +kernel

private theorem g32 : checkGrid 32 = true := by decide +kernel

private theorem g48 : checkGrid 48 = true := by decide +kernel

private theorem g64 : checkGrid 64 = true := by decide +kernel

theorem small_step (m i j : ℕ) (hm : 16 ∣ m) (hm' : m ≤ 64) (hi : i < m) (hj : j < m) :
    checkStep m i j = true := by
  have h : checkGrid m = true := by
    rcases (show m = 16 ∨ m = 32 ∨ m = 48 ∨ m = 64 by omega) with rfl|rfl|rfl|rfl
    · exact g16
    · exact g32
    · exact g48
    · exact g64
  unfold checkGrid at h
  exact List.all_eq_true.mp (List.all_eq_true.mp h i (List.mem_range.mpr hi)) j
    (List.mem_range.mpr hj)

end Fault.Arithmetic.Q2

/- Propagate the bounded grid checks to arbitrary multiples of 16. -/
namespace Fault.Arithmetic.Q2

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

theorem step_ok (m i j : ℕ) (hm : 16 ∣ m) (hi : i < m) (hj : j < m) :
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

/- Convert the bounded checks to congruences of current columns. -/

theorem propagate {m : ℕ} {T : Columns} (t : Wire m 1 (-1) T)
    (hm : 16 ∣ m) (hp : 16 ≤ m)
    (init : ∀ j, j < m → Modulo 2 6 (16 * m * T 1 j) (initT j)) :
    ∀ i, i ≤ m → ∀ j, j < m → Modulo 2 6 (16 * m * T i j) (Z m i j) := by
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
      · simp; exact Modulo.zero 2 6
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
    have up : Modulo 2 6
        (16 * m * (if j + 1 < m then T r (j + 1) else -1 * T r j))
        ((if j + 1 < m then Z m r (j + 1) else 63 * Z m r j : ℕ) : ℤ) := by
      split
      · exact v _ (by omega)
      · have b := (v j hj).neg
        rw [neg_one_mul, mul_neg]
        apply b.changeInt
        push_cast
        exact ⟨-(Z m r j : ℤ), by ring⟩
    have f := ((((Modulo.int 2 6 4).mul (v j hj)).sub
      (ih (r - 1) (by omega) (by omega) j hj)).sub (v (j - 1) (by omega))).sub up
    have e := t.step r (by omega) (by omega) j hj
    rw [show T (r + 1) j = 4 * T r j - T (r - 1) j - T r (j - 1)-
        (if j + 1 < m then T r (j + 1) else -1 * T r j) by linarith]
    convert f.changeInt (s := (Z m (r + 1) j : ℤ)) ?_ using 1
    · by_cases hb : j + 1 < m <;> simp [hb] <;> ring
    · by_cases hb : j + 1 < m <;> simp [hb] at h ⊢ <;> omega

/- Properties of the periodic tables used in the upper wedge. -/

theorem above_key (i j : ℕ) : above i j % 32 ≠ 0 ∧
    ((i % 8 = 1 ∨ i % 8 = 7) → (j % 8 = 0 ∨ j % 8 = 7) → above i j = 60) := by
  have h : ∀ a b : Fin 8, above a b % 32 ≠ 0 ∧
      ((a.val = 1 ∨ a.val = 7) → (b.val = 0 ∨ b.val = 7) → above a b = 60) := by decide +kernel
  simpa [above] using h ⟨i % 8, by omega⟩ ⟨j % 8, by omega⟩

theorem below_key (i j : ℕ) (hi : i % 2 = 1) : below i j % 8 = 4 := by
  have h : ∀ a b : Fin 8, a.val % 2 = 1 → below a b % 8 = 4 := by decide +kernel
  simpa [below] using h ⟨i % 8, by omega⟩ ⟨j % 8, by omega⟩ (by change i % 8 % 2 = 1; omega)

theorem strip_key (i d : ℕ) (hd : d < 4) : strip i d % 2 = 1 := by
  have h : ∀ a : Fin 16, ∀ b : Fin 4, strip a b % 2 = 1 := by decide +kernel
  simpa [strip] using h ⟨i % 16, by omega⟩ ⟨d, hd⟩

theorem strip_along (i : ℕ) (hi : i % 16 = 0) :
    strip i 1 % 16 = 1 ∧ strip i 2 % 16 = 15 := by
  unfold strip
  rw [hi]
  decide +kernel

theorem strip_odd₁ (i : ℕ) (hi : i % 16 = 1) : strip i 1 % 16 = 15 := by
  unfold strip
  rw [hi]
  decide +kernel

theorem strip_odd₂ (i : ℕ) (hi : i % 16 = 15) : strip i 2 % 16 = 1 := by
  unfold strip
  rw [hi]
  decide +kernel

theorem value_key {m i j : ℕ} (hi : 1 ≤ i) (hj : j < m)
    (hn : ¬(i = 1 ∧ j = 0)) (h : j ≤ i + 1 ∨ i % 2 = 1) :
    Z m i j %32 ≠ 0 ∧ ((j = i ∨ j + 1 = i) → Z m i j % 8 ≠ 0) := by
  unfold Z
  simp only [if_neg (show i ≠ 0 by omega), if_neg hn]
  split
  · omega
  split
  · omega
  split
  · omega
  unfold rightSide
  split
  · exact ⟨(above_key i j).1, by omega⟩
  split
  · have := below_key i j (by omega)
    omega
  have := strip_key i (j + 2 - i) (by omega)
  omega

theorem z_of_miss {m i j : ℕ} (hm : 16 ∣ m) (hi : 1 ≤ i) (_hi' : i ≤ m)
    (hn : ¬(i = 1 ∧ j = 0)) (h : Miss m i j) :
    Z m i j = rightSide i j := by
  unfold Miss at h
  unfold Z
  split_ifs <;> first | rfl | omega

/- Arithmetic interface at the quarter. It separates the upper/odd-cut
   calculation from the regularity of the lower-wedge transfer. -/

variable {m i j : ℕ} {H V T : ℝ}

def diag (i j : ℕ) : Prop := j + 1 = i ∨ j = i

instance (i j : ℕ) : Decidable (diag i j) := by unfold diag; infer_instance

structure Easy (m i j : ℕ) (H V : ℝ) : Prop where
  h : Regular 2 (4 * H)
  v : Regular 2 (4 * V)
  off : ¬ diag i j → Regular 2 H ∧ Regular 2 V
  north : i = 1 → j = 0 → Modulo 2 1 (4 * H) 1 ∧ Modulo 2 1 (4 * V) 1
  gain : 2 ∣ i → ¬diag i j → Regular 2 (H / 2)
  block : i < m → i % 32 = 0 → Modulo 2 6 (4 * V) (if diag i j then 1 else 0)
  single : (i % 32 = 1 ∨ i % 32 = 31) → (j % 32 = 0 ∨ j % 32 = 31) →
    (j + 1 = i → Modulo 2 4 (4 * V) 3) ∧ (j = i → Modulo 2 4 (4 * V) (-1)) ∧
    (j ≥ i + 1 → Modulo 2 6 (4 * V) 0) ∧
    (j + 2 ≤ i → Modulo 2 4 V (if i % 32 = 1 then 1 else -1))

private theorem small_inv {n : ℕ} {z : ℝ} (a : Modulo 2 6 z n)
    (h : n % 32 ≠ 0) : Regular 2 (16 / z) := by
  have e := a.weaken (j := 5) (by decide)
  have b : ¬Modulo 2 5 z 0 := fun f => e.impossible f (by norm_num; omega)
  simpa [show (2 : ℝ)^4 = 16 by norm_num] using a.regular.inv_bound (k := 4) b

private theorem from16 {n : ℕ} {z : ℝ} (a : Modulo 2 6 z n) {s : ℤ}
    (h : (n : ℤ) % 16 = s % 16) : Modulo 2 4 z s :=
  (a.weaken (by decide : 4 ≤ 6)).changeInt (by norm_num; omega)

private theorem singleBits (e : Easy m i j H V)
    (hi : i % 32 = 1 ∨ i % 32 = 31) (hj : j % 32 = 0 ∨ j % 32 = 31)
    {z : ℝ} (h : Modulo 2 6 z (rightSide i j)) (inv : Regular 2 (16 / z)) :
    Bits (4 * V / z) := by
  obtain ⟨a, b, c, d⟩ := e.single hi hj
  by_cases ha : j + 1 = i
  · have f : rightSide i j % 16 = 15 := by
      unfold rightSide
      rw [if_neg (by omega), if_neg (by omega), show j + 2 - i = 1 by omega]
      exact strip_odd₁ i (by omega)
    exact bitsQuot (a ha) (from16 h (s := -1) (by omega)) (by decide) (l := -3)
      (by decide) (by decide)
  by_cases hb : j = i
  · have f : rightSide i j % 16 = 1 := by
      unfold rightSide
      rw [if_neg (by omega), if_neg (by omega), show j + 2 - i = 2 by omega]
      exact strip_odd₂ i (by omega)
    exact bitsQuot (b hb) (from16 h (s := 1) (by omega)) (by decide) (l := -1)
      (by decide) (by decide)
  by_cases hc : j ≥ i + 1
  · exact bits0 (c hc) inv
  by_cases hd : j + 2 = i
  · have v := (e.off (by unfold diag; omega)).2
    have zodd : rightSide i j % 2 = 1 := by
      unfold rightSide
      rw [if_neg (by omega), if_neg (by omega)]
      exact strip_key i _ (by omega)
    have w : Modulo 2 2 (4 * V) 0 := by
      simpa [show (2 : ℝ)^2 = 4 by norm_num] using Modulo.ofRegular v 2
    exact bits4 w (h.odd (by omega))
  have u : rightSide i j = 60 := by
    unfold rightSide
    rw [if_pos (by omega)]
    exact (above_key i j).2 (by omega) (by omega)
  have t : Modulo 2 6 z (-4) := h.changeInt (by rw [u]; decide)
  have w := d (by omega)
  split at w
  · exact bitsQuot4 w t (l := -1) (by decide) (by decide)
  · exact bitsQuot4 w t (l := 1) (by decide) (by decide)

private theorem odd_small (p : i % 2 = 1) : rightSide i j % 16 ≠ 0 := by
  unfold rightSide
  split
  · have h : ∀ a b : Fin 8, a.val % 2 = 1 → above a b % 16 ≠ 0 := by decide +kernel
    simpa [above] using h ⟨i % 8, by omega⟩ ⟨j % 8, by omega⟩ (by change i % 8 % 2 = 1; omega)
  split
  · have h := below_key i j p
    omega
  have t := strip_key i (j + 2 - i) (by omega)
  omega

private theorem miss_gain (e : Easy m i j H V)
    {z : ℝ} (t : Modulo 2 6 z (rightSide i j)) (inv : Regular 2 (16 / z))
    (u : Miss m i j) : Regular 2 (8 * H / z) := by
  by_cases d : diag i j
  · have p : rightSide i j % 2 = 1 := by
      unfold diag at d
      unfold rightSide
      rw [if_neg (by omega), if_neg (by omega)]
      exact strip_key i _ (by omega)
    have v := t.regular.inv_bound (k := 1) (fun h =>
      (t.weaken (by decide : 2 ≤ 6)).impossible h (by norm_num; omega))
    convert e.h.mul v using 1; ring
  rcases u.2.2 with a|a
  · convert (e.gain (by omega) d).mul inv using 1; ring
  have p := odd_small (j := j) (i := i) (by omega)
  have v := t.regular.inv_bound (k := 3) (fun h =>
    (t.weaken (by decide : 4 ≤ 6)).impossible h (by norm_num; omega))
  convert (e.off d).1.mul v using 1; ring

theorem upper {c : ℝ} (hm : 16 ∣ m)
    (hi : 1 ≤ i) (hi' : i ≤ m) (hj : j < m)
    (hn : ¬(i = 1 ∧ j = 0)) (h : j ≤ i + 1 ∨ i % 2 = 1)
    (e : Easy m i j H V) (t : Modulo 2 6 (16 * m * T) (Z m i j)) :
    Dossier m (2 * m) c i j (H / T) (V / T) := by
  have a := value_key hi hj hn h
  apply upperDossier (by omega) (by omega) e.h e.v t.regular
  · exact fun f => (t.weaken (by decide : 5 ≤ 6)).impossible f
      (by have := a.1; norm_num; omega)
  · by_cases hd : diag i j
    · have := a.2 (by unfold diag at hd; omega)
      exact Or.inr (fun f => (t.weaken (by decide : 3 ≤ 6)).impossible f (by norm_num; omega))
    exact Or.inl (e.off hd)
  · intro mis
    have inv := small_inv t a.1
    rw [z_of_miss hm hi hi' hn mis] at t
    exact miss_gain e t inv mis
  intro mis
  have inv := small_inv t a.1
  rw [z_of_miss hm hi hi' hn mis] at t
  rcases mis.2.2 with u | ⟨u, v⟩
  · have f := e.block mis.1 u
    split at f
    · rename_i w
      unfold rightSide at t
      rcases w with w | w
      · rw [if_neg (by omega), if_neg (by omega), show j + 2 - i = 1 by omega] at t
        have := (strip_along i (by omega)).1
        exact bitsQuot (f.weaken (by decide : 4 ≤ 6)) (from16 t (s := 1) (by omega))
          (by decide) (l := 1) (by decide) (by decide)
      · rw [if_neg (by omega), if_neg (by omega), show j + 2 - i = 2 by omega] at t
        have := (strip_along i (by omega)).2
        exact bitsQuot (f.weaken (by decide : 4 ≤ 6)) (from16 t (s := -1) (by omega))
          (by decide) (l := -1) (by decide) (by decide)
    exact bits0 f inv
  exact singleBits e u v t inv

end Fault.Arithmetic.Q2

namespace Fault.Arithmetic.Q2
variable {m i : ℕ} {σ : ℝ} {F : Columns}

theorem Q_off (σ : ℝ) (hi : 1 ≤ i) (h : i ≤ m) (j : Fin m) (e : ¬diag i j.val) :
    act (Q (K m σ) i) (pulse m 0) j = 0 := by
  unfold diag at e
  rcases Nat.eq_or_lt_of_le h with rfl|a
  · rw [Q_last _ hi, Pi.smul_apply, pulse, if_neg (by omega), smul_zero]
  rw [Q_head _ hi a, Pi.add_apply, pulse, pulse, if_neg (by omega), if_neg (by omega), add_zero]

theorem Q_face (σ : ℝ) (hi : 1 ≤ i) (h : i < m) (j : Fin m) :
    act (Q (K m σ) i) (pulse m 0) j = if diag i j.val then 1 else 0 := by
  rw [Q_head _ hi h, Pi.add_apply, pulse, pulse]
  unfold diag
  split_ifs <;> first | omega | norm_num

theorem easy_basic (hp : 13 ≤ m) (hi : 1 ≤ i) (b : i ≤ m) (j : Fin m)
    (h : RC (K m σ)) (g : ∃ z, RC z ∧ (4 : ℝ) • col m F i =
        act (Q (A m σ) i - P (A m σ) i * (4 * z)) (pulse m 0)) :
    Regular 2 (4 * F i j.val) ∧
    (¬diag i j.val → Regular 2 (F i j.val)) ∧
    (i = 1 → j.val = 0 → Modulo 2 1 (4 * F i j.val) 1) := by
  obtain ⟨z, hz, e⟩ := g
  have hA := (RC.lit 4).sub h
  have r := (hA.chebQ i).sub ((hA.chebP i).mul ((RC.lit 4).mul hz))
  have q := r.ap (pulse_reg m 0) j
  change Regular 2 (act (Q (A m σ) i - P (A m σ) i * (4 * z)) (pulse m 0) j) at q
  rw [← e] at q
  refine ⟨q, ?_⟩
  obtain ⟨u, hu, d⟩ := q_shift h i
  have k : Q (A m σ) i - P (A m σ) i * (4 * z) =
      (-1)^i * Q (K m σ) i + 4 * ((-1)^i * u - P (A m σ) i * z) := by
    have f : Q (A m σ) i = (-1)^i * (Q (K m σ) i + 4 * u) := by
      rw [show A m σ = -(K m σ - 4) by unfold A; ring, Qneg, d]
    rw [f]; ring
  let v := act ((-1)^i * u - P (A m σ) i * z) (pulse m 0)
  have hv : RV v := ((((RC.one.neg.pow i).mul hu).sub ((hA.chebP i).mul hz))).ap
    (pulse_reg _ _)
  have y := congrFun e j
  rw [k, act_add, act_mul, act_mul, act_four, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Pi.smul_apply, smul_eq_mul] at y
  change 4 * F i j.val =
    act ((-1)^i) (act (Q (K m σ) i) (pulse m 0)) j + 4 * v j at y
  constructor
  · intro n
    have a : (-1 : Cen (path m σ))^i = castR ((-1 : ℝ)^i) := by
      rw [castR, map_pow, map_neg, map_one]
    rw [a, act_real, Pi.smul_apply, smul_eq_mul, Q_off σ hi b j n] at y
    rw [show F i j.val = v j by linarith]
    exact hv j
  · intro a d
    have h1 : (-1 : Cen (path m σ))^i = -1 := by rw [a, pow_one]
    rw [h1, act_neg, act_one, Pi.neg_apply, Q_face σ hi (by omega) j,
      if_pos (by unfold diag; omega)] at y
    refine ⟨_, (regular2.mul (hv j)).sub (Regular.one 2), ?_⟩
    norm_num; linarith

end Fault.Arithmetic.Q2

namespace Fault.Arithmetic.Q2
variable {m i : ℕ} {f : Frame m} {F : Columns}

theorem q_face_deep (hi : 1 ≤ i) (h : i < m) (j : Fin m) :
    ∃ u, Regular 2 u ∧ sample j (Q (A m (-1)) i) =
      (-1 : ℝ)^i * ((if diag i j.val then 1 else 0)-
        4 * i * (if j.val < i then 1 else 0) + 8 * i * sample j (jval (Km m) i 1)) + 64 * u := by
  obtain ⟨v, hv, e⟩ := q_deep (Km_reg m) i
  refine ⟨_, ((Regular.one 2).neg.pow i).mul (sample_regular j hv), ?_⟩
  have c : sample j (Q (Km m) i) = if diag i j.val then 1 else 0 := Q_face _ hi h j
  have d : sample j (P (Km m) i) = if j.val < i then 1 else 0 := by
    rw [sample_eq, P_head _ _ h.le]; rfl
  rw [show A m (-1) = -(Km m - 4) by unfold A; ring, Qneg, e,
    show (-1 : M m)^i = sc ((-1 : ℝ)^i) by unfold sc; rw [map_pow, map_neg, map_one],
    map_sc, map_add, map_add, map_sub, mul_assoc 4, mul_assoc 8,
    map_num _ 4, map_num _ 8, map_num _ 64,
    show (i : M m) = sc (i : ℝ) by unfold sc; rw [map_natCast],
    map_sc, map_sc, c, d]
  ring

namespace Tr
variable (q : Tr f)
include q

theorem v_face_deep (hm : 16 ∣ m) (hp : 13 ≤ m) (w : Wire m (-1) (-1) F)
    (hi : 1 ≤ i) (h : i < m) (j : Fin m) :
    ∃ u, Regular 2 u ∧ 4 * F i j.val =
      (-1 : ℝ)^i * ((if diag i j.val then 1 else 0)-
        4 * i * (if j.val < i then 1 else 0) + 8 * i * sample j (jval (Km m) i 1)) + 64 * u := by
  obtain ⟨v, hv, e⟩ := q_face_deep hi h j
  obtain ⟨d, hd⟩ := hm
  have p : 4 * (m : M m) = 64 * (d : M m) := by
    have a : (m : M m) = 16 * (d : M m) := by
      simpa using congrArg (fun n : ℕ => (n : M m)) hd
    rw [a]; ring
  have g := sample_regular j ((((RC.lit 4).sub (Km_reg m)).chebP i).mul
    ((RC.nat d).mul (q.sV (by omega)).reg))
  refine ⟨_, hv.sub g, ?_⟩
  have y := congrFun (q.wireV (by omega) hp w h.le) j
  rw [← sample_eq, Pi.smul_apply, smul_eq_mul, map_sub, e,
    show P (A m (-1)) i * (4 * (m : M m) * q.V) =
      64 * (P (A m (-1)) i * ((d : M m) * q.V)) by rw [p]; ring, map_num _ 64] at y
  change 4 * F i j.val = _ at y
  rw [y]; ring

theorem v_block (hm : 16 ∣ m) (hp : 13 ≤ m) (w : Wire m (-1) (-1) F)
    (hi : 1 ≤ i) (h : i < m) (j : Fin m) (a : i % 32 = 0) :
    Modulo 2 6 (4 * F i j.val) (if diag i j.val then 1 else 0) := by
  obtain ⟨u, hu, e⟩ := q.v_face_deep (by omega) hp w hi (by omega) j
  rw [even_pow (by omega), one_mul] at e
  obtain ⟨d, hd⟩ : 32 ∣ i := by omega
  have g := sample_regular j (jval_reg (Km_reg m) i)
  have b : Regular 2 (if j.val < i then 1 else 0) := by
    split <;> [exact Regular.one _; exact Regular.zero _]
  have k := (Regular.nat 2 d).mul
    ((((regular2.pow 2).mul g).sub ((regular2.pow 1).mul b)))
  refine ⟨_, k.add hu, ?_⟩
  rw [e, show (i : ℝ) = 32 * (d : ℝ) by simpa using congrArg (fun n : ℕ => (n : ℝ)) hd]
  push_cast
  split_ifs <;> norm_num <;> ring

theorem v_single (hm : 16 ∣ m) (hp : 13 ≤ m) (w : Wire m (-1) (-1) F)
    (hi : 1 ≤ i) (h : i ≤ m) (j : Fin m) (a : i % 32 = 1 ∨ i % 32 = 31)
    (b : j.val % 32 = 0 ∨ j.val % 32 = 31) :
    Modulo 2 6 (4 * F i j.val) (4 * (i : ℤ) * (if j.val < i then 1 else 0)-
      (if diag i j.val then 1 else 0)) := by
  obtain ⟨u, hu, e⟩ := q.v_face_deep (by omega) hp w hi (by omega) j
  obtain ⟨v, hv, g⟩ := odd_der_div j h a b
  have s : (-1 : ℝ)^i = -1 := by
    obtain ⟨k, rfl⟩ : ∃ k, i = 2 * k + 1 := ⟨i / 2, by omega⟩
    rw [pow_succ, even_pow (by omega), one_mul]
  refine ⟨_, hu.sub (((regular2.pow 1).mul (Regular.nat 2 i)).mul hv), ?_⟩
  rw [e, s, g]
  split_ifs <;> norm_num <;> ring

end Tr
end Fault.Arithmetic.Q2

/- One extra factor of two in H for even cuts off the two diagonal
   positions. This supplies the extra factor required in
   the Hidden signature when the half-side has 2-part 16. -/
namespace Fault.Arithmetic.Q2
variable {m i : ℕ} {H : Columns}

theorem Q_even_plus (m : ℕ) (h : 2 ∣ i) :
    ∃ v, RC v ∧ Q (A m 1) i = Q (Kp m) i + 8 * v := by
  obtain ⟨u, hu, e⟩ := q_deep (Kp_reg m) i
  obtain ⟨r, hr⟩ := h
  have a : (i : Mp m) = 2 * (r : Mp m) := by
    simpa using congrArg (fun n : ℕ => (n : Mp m)) hr
  refine ⟨_, ((((RC.nat r).mul ((Kp_reg m).chebP i)).neg).add
    ((RC.nat i).mul (jval_reg (Kp_reg m) i))).add ((RC.lit 8).mul hu), ?_⟩
  rw [show A m 1 = -(Kp m - 4) by unfold A; ring, Qneg, even_pow (by omega), e, a]
  ring

theorem gain_plus (hi : 1 ≤ i) (h : i ≤ m) (j : Fin m)
    {y u : Mp m} (hy : RC y) (hu : RC u)
    (e : (4 : ℝ) • col m H i =
      act (Q (A m 1) i - P (A m 1) i * (4 * (y * (P (Kp m) m + 2 * u)))) (pulse m 0))
    (a : 2 ∣ i) (b : ¬diag i j.val) : Regular 2 (H i j.val / 2) := by
  obtain ⟨v, hv, z⟩ := Q_even_plus m a
  obtain ⟨r, hr⟩ := a
  have c : (i : Mp m) = 2 * (r : Mp m) := by
    simpa using congrArg (fun n : ℕ => (n : Mp m)) hr
  let w := v - y * ((r : Mp m) * P (Kp m) m + P (A m 1) i * u)
  have hw : RC w := hv.sub (hy.mul (((RC.nat r).mul ((Kp_reg m).chebP m)).add
    ((((RC.lit 4).sub (Kp_reg m)).chebP i).mul hu)))
  have d : Q (A m 1) i - P (A m 1) i * (4 * (y * (P (Kp m) m + 2 * u))) =
      Q (Kp m) i + 8 * w := by
    rw [z]
    calc
      _ = Q (Kp m) i + 8 * v - 4 * y * (P (A m 1) i * P (Kp m) m + 2 * (P (A m 1) i * u)) := by ring
      _ = _ := by rw [P_times_Kp, c]; unfold w; ring
  have eq := congrFun e j
  rw [d, act_add, act_mul, act_num 8, Pi.add_apply, Q_off _ hi h j b,
    Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul] at eq
  change 4 * H i j.val = _ at eq
  rw [show H i j.val / 2 = act w (pulse m 0) j by linarith]
  exact hw.ap (pulse_reg _ _) j

end Fault.Arithmetic.Q2

namespace Fault.Arithmetic.Q2

variable {m i : ℕ} {f : Frame m} {H V : Columns}

theorem Tr.easy (q : Tr f) (hm : 16 ∣ m) (hp : 13 ≤ m)
    (u : Wire m 1 1 H) (v : Wire m (-1) (-1) V)
    (hi : 1 ≤ i) (h : i ≤ m) (j : Fin m) :
    Easy m i j.val (H i j.val) (V i j.val) := by
  obtain ⟨y, x, hy, hx, t⟩ := solveH hm hp u h
  have a := easy_basic hp hi h j (Kp_reg m)
    (F := H) ⟨_, hy.mul (((Kp_reg m).chebP m).add ((RC.lit 2).mul hx)), t⟩
  have c : ∃ z, RC z ∧ (4 : ℝ) • col m V i =
      act (Q (A m (-1)) i - P (A m (-1)) i * (4 * z)) (pulse m 0) := by
    refine ⟨_, (RC.nat m).mul (q.sV (by omega)).reg, ?_⟩
    rw [← mul_assoc]
    exact q.wireV (by omega) hp v h
  have b := easy_basic hp hi h j (Km_reg m) c
  refine ⟨a.1, b.1, fun n => ⟨a.2.1 n, b.2.1 n⟩,
    fun e d => ⟨a.2.2 e d, b.2.2 e d⟩, gain_plus hi h j hy hx t,
    fun h' => q.v_block hm hp v hi h' j, ?_⟩
  intro p t
  have e := q.v_single hm hp v hi h j p t
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro d
    rw [if_pos (show j.val < i by omega), if_pos (show diag i j.val from Or.inl d)] at e
    exact (e.weaken (by decide : 4 ≤ 6)).changeInt (by norm_num; omega)
  · intro d
    rw [if_neg (show ¬ j.val < i by omega), if_pos (show diag i j.val from Or.inr d)] at e
    exact (e.weaken (by decide : 4 ≤ 6)).changeInt (by norm_num)
  · intro d
    rw [if_neg (show ¬ j.val < i by omega), if_neg (show ¬diag i j.val by unfold diag; omega)] at e
    simpa only [mul_zero, sub_zero] using e
  · intro d
    rw [if_pos (show j.val < i by omega), if_neg (show ¬diag i j.val by unfold diag; omega),
      mul_one, sub_zero, show (4 : ℤ) * i = 2 * (2 * i) by ring] at e
    have z := e.divideTwo.divideTwo
    rw [show 4 * V i j.val / 2 / 2 = V i j.val by ring] at z
    exact z.changeInt (by norm_num; split <;> omega)

end Fault.Arithmetic.Q2

namespace Fault.Arithmetic.Q2
variable {m : ℕ} {f : Frame m}

def tailL : Co := [21, 42, 0, 25, 13, 35, 23, 3, 39, 52]

def lowL (l : ℕ) := evalLow (fun a => U a l) 5 0 tailL

def corr (j : ℕ) : ℤ := if j = 0 then 300 else if j = 1 then 69 else if j = 2 then 63 else 0

theorem lowL_check : ((List.range 32).all fun l =>
    (4 * lowL l - (digit 195442834131220 ((8 - l % 8) % 8) : ℤ)) % 64 == 0) = true :=
  by decide +kernel

theorem init_check (hm : 16 ∣ m) (j : Fin m) :
    (2 : ℤ)^6 ∣ corr j.val + 2 * (2 * lowL ((m - j.val) % 32)) - initT j.val := by
  have h := List.all_eq_true.mp lowL_check ((m - j.val) % 32)
    (List.mem_range.mpr (Nat.mod_lt _ (by decide)))
  rw [show (8 - (m - j.val) % 32 % 8) % 8 = j.val % 8 by omega,
    beq_iff_eq] at h
  unfold corr initT
  norm_num
  split_ifs <;> omega

theorem corr_eq (hp : 13 ≤ m) (j : Fin m) :
    sample j (63 * (Km m)^2 + 6 * Km m + 168) = (corr j.val : ℝ) := by
  have p : 63 * (Km m)^2 + 6 * Km m + 168 = 63 * Q (Km m) 2 + 6 * Q (Km m) 1 + 294 * 1 := by
    rw [Q2step _ 0, Q1, Q0]; ring
  rw [p, map_add, map_add, map_num _ 63, map_num _ 6, map_num _ 294, sample_eq,
    sample_eq, sample_eq, Q_head _ (by decide) (by omega), Q_head _ (by decide) (by omega),
    act_one, Pi.add_apply, Pi.add_apply]
  unfold pulse corr
  norm_num
  split_ifs <;> first | omega | norm_num

theorem K2_peval (f : Frame m) :
    Km m^2 * peval f.t LCo =
      (63 * Km m^2 + 6 * Km m + 168) + 4 * (f.t * peval f.t tailL) := by
  change Km m^2 * (((63 : ℤ) : M m) + f.t * (((3 : ℤ) : M m) + f.t * (((42 : ℤ) : M m)+
    f.t * peval f.t tailL))) = _
  simp only [Int.cast_ofNat]
  calc
    _ = 63 * Km m^2 + 3 * Km m * (Km m * f.t)+
        (Km m * f.t)^2 * (42 + f.t * peval f.t tailL) := by ring
    _ = _ := by rw [f.kt]; ring

theorem series_tail (f : Frame m) : ∃ u, RC u ∧ f.t^13 = 64 * u := by
  obtain ⟨v, hv, e⟩ := f.depth 6 (by decide)
  refine ⟨_, hv.mul (f.ht.pow 6), ?_⟩
  rw [show 13 = 6 + 1 + 6 by rfl, pow_add, e]
  ring

theorem K2_err {x : M m} (h : Ap f 13 x LCo) :
    ∃ u, RC u ∧ Km m^2 * x = Km m^2 * peval f.t LCo +64 * u := by
  obtain ⟨u, v, a, b, e⟩ := h
  obtain ⟨z, hz, d⟩ := series_tail f
  refine ⟨_, ((Km_reg _).pow 2).mul (a.reg.add (hz.mul b.reg)), ?_⟩
  rw [d] at e
  rw [show x = peval f.t LCo + (64 * u + 64 * z * v) by rw [← e, add_sub_cancel]]
  ring

theorem initial_main (q : Tr f) (hm : 16 ∣ m) (hp : 13 ≤ m) (j : Fin m) :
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

end Fault.Arithmetic.Q2

/- Dyadic classification for the folded grid of half-side divisible by 16. -/
namespace Fault.Arithmetic.Q2

theorem initial {m : ℕ} {f : Frame m} (q : Tr f) (hm : 16 ∣ m) (hp : 13 ≤ m)
    {T : Columns} (w : Wire m 1 (-1) T) (j : Fin m) :
    Modulo 2 6 (16 * m * T 1 j.val) (initT j.val) := by
  have d := congrFun (q.wireG hm hp w (i := 1) (by omega)) j
  rw [Q1, P1, one_mul, ← sample_eq, map_add,
    show (m : M m) = sc (m : ℝ) by unfold sc; rw [map_natCast], map_sc,
    Pi.smul_apply, smul_eq_mul] at d
  have e : sample j (Km m^2 * q.L) = 4 * sample j (Frame.z^2 * q.L) := by
    rw [Frame.xy, mul_pow, show (2 : M m)^2 = 4 by norm_num, mul_assoc, map_num _ 4]
  change 4 * (m : ℝ) * T 1 j.val = _ at d
  have a : 16 * m * T 1 j.val = sample j (Km m^2 * q.L) + 4 * m * sample j (A m (-1)) := by
    rw [e]; linarith
  have b : Modulo 2 6 (4 * m * sample j (A m (-1))) 0 := by
    have r := sample_regular j ((RC.lit 4).sub (Km_reg m))
    refine ⟨_, (mul16 hm).mul r, ?_⟩
    norm_num; ring
  rw [a]
  simpa only [add_zero] using (initial_main q hm hp j).add b

/-- All lower and upper wedge estimates, with no bound on the size of the
    grid or the two-part of an interior cut. -/
theorem classified (m : ℕ) (H V T : Columns) (hm : 16 ∣ m) (hp : 16 ≤ m)
    (Q : Quarter m H V T) : Classified m H V T := by
  have b : 13 ≤ m := by omega
  obtain ⟨f⟩ := Frame.exists_frame (m := m) (by omega) (by omega)
  obtain ⟨q⟩ := f.transfer (by omega)
  have t := propagate Q.t (by omega) (by omega)
    (fun j hj => initial q hm b Q.t ⟨j, hj⟩)
  intro i hi hi' j hj
  have e : Easy m i j (H i j) (V i j) := q.easy hm b Q.h Q.v hi hi' ⟨j, hj⟩
  by_cases n : i = 1 ∧ j = 0
  · obtain ⟨rfl, rfl⟩ := n
    obtain ⟨a, d⟩ := e.north rfl rfl
    exact cornerDossier Q a d
  by_cases u : j ≤ i + 1 ∨ i % 2 = 1
  · exact upper hm hi hi' hj n u e (t i hi' j hj)
  obtain ⟨k, rfl⟩ : 2 ∣ i := by omega
  exact q.lower hm hp Q (k := k) (by omega) ⟨j, hj⟩ (show 2 * k + 2 ≤ j by omega) _

end Fault.Arithmetic.Q2
