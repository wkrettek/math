import GridFault.Parity.Moments

/-!
# Residue tables and the lower half
-/

noncomputable section

namespace Fault.Arithmetic.Q2
variable {m : ℕ} (f : Frame m)

theorem probe_sample (hm : 16 ∣ m) (hp : 13 ≤ m) (j : Fin m) :
    Probe f 5 j.val 5 (sample j) (fun a => U a ((m - j.val) % 32)) := by
  refine ⟨by decide, fun a ha => sample_z j ha,
    fun _ h => moment5 f hm hp (by omega) j, ?_⟩
  intro x h
  obtain ⟨v, hv, e⟩ := f.depth 5 (by decide)
  rw [e]
  rw [show (2 : M m)^5 = 32 by norm_num, mul_assoc, map_num _ 32]
  refine ⟨_, sample_regular j (hv.mul h.reg), ?_⟩
  norm_num

def theta (hp : 13 ≤ m) : M m →ₗ[ℝ] ℝ := ((-1 : ℝ) / 2) • pair hp

theorem theta_eq (hp : 13 ≤ m) (x : M m) : theta hp x = -(pair hp x) / 2 := by
  unfold theta
  rw [LinearMap.smul_apply, smul_eq_mul]
  ring

theorem theta_moment (hm : 16 ∣ m) (hp : 13 ≤ m) {a : ℕ} (ha : a < 8) :
    Modulo 2 6 (theta hp (f.t^(a + 1))) (if a < 2 then 1 else 0) := by
  rw [theta_eq]
  apply Modulo.divideTwo
  have p := (pair_moment f hm hp ha).neg
  by_cases h : a < 2 <;> simpa only [h, ite_true, ite_false, neg_zero, neg_neg, mul_one, mul_zero] using p

theorem theta_tiny (hm : 16 ∣ m) (hp : 13 ≤ m) {a : ℕ} (ha : 2 ≤ a) (hb : a ≤ 8)
    (x : M m) (h : Series f x) :
    Modulo 2 6 (theta hp (f.t^(a + 1) * x)) 0 := by
  suffices aux : ∀ n a, 2 ≤ a → n + a = 8 → ∀ y, Series f y →
      Modulo 2 6 (theta hp (f.t^(a + 1) * y)) 0 from aux (8 - a) a ha (by omega) x h
  intro n
  induction n with
  | zero =>
    intro a _ e y hy
    obtain ⟨u, hu, q⟩ := f.t9
    rw [show a = 8 by omega, q, mul_assoc, theta_eq, map_num _ 128]
    refine ⟨_, (pair_regular hp (hu.mul hy.reg)).neg, ?_⟩
    norm_num; ring
  | succ n ih =>
    intro a a2 e y hy
    obtain ⟨c, w, hc, hw, g⟩ := hy.split
    rw [g, mul_add, mul_comm _ (sc _), ← mul_assoc _ f.t w, ← pow_succ, map_add, map_sc]
    have z := theta_moment f hm hp (a := a) (by omega)
    rw [if_neg (by omega)] at z
    obtain ⟨u, hu, d⟩ := z
    have m0 : Modulo 2 6 (c * theta hp (f.t^(a + 1))) 0 := by
      refine ⟨_, hc.mul hu, ?_⟩
      rw [d, Int.cast_zero]; ring
    exact m0.add (ih (a + 1) (by omega) (by omega) w hw)

theorem probe_pair (hm : 16 ∣ m) (hp : 13 ≤ m) :
    Probe f 6 (m - 2) 2 (theta hp) (fun _ => 1) := by
  refine ⟨by decide, ?_, ?_, theta_tiny f hm hp le_rfl (by decide)⟩
  · intro a ha
    rw [theta_eq, pair_z hp ha, neg_zero, zero_div]
  · intro a ha
    simpa only [if_pos ha] using theta_moment f hm hp (a := a) (by omega)

end Fault.Arithmetic.Q2

namespace Fault.Arithmetic.Q2

def power (l : Co) : ℕ → Co
| 0 => [1]
| r + 1 => times 13 (power l r) l

def hCo (r : ℕ) := times 13 (times 13 [1, -1] (power [1, 0, -1] r)) HCo
def vCo (r : ℕ) := times 13 (times 13 [1, -2] (power [1, -4, 3] r)) VCo
def gCo (r : ℕ) := times 13 (times 13 [-1, 2] (power [1, -4, 3] r)) LCo

def hRaw (r a : ℕ) := evalLow (fun _ => 1) 2 0 ((hCo r).drop (2 * r + a + 1))
def hInit (r a : ℕ) : ℤ := if a < 6 then 2^a * hRaw r a else 0

def vRaw (r l : ℕ) := evalLow (fun a => U a (l % 32)) 5 0 ((vCo r).drop (2 * r + 1 + 1))
def gRaw (r l : ℕ) := evalLow (fun a => U a (l % 32)) 5 0 ((gCo r).drop (2 * r + 3 + 1))

noncomputable section
variable {m : ℕ} {f : Frame m}

theorem Ap.pow {x : M m} {l : Co} (a : Ap f 13 x l) (r : ℕ) :
    Ap f 13 (x^r) (power l r) := by
  induction r with
  | zero => rw [pow_zero]; exact Ap.one _ _
  | succ r ih => rw [pow_succ]; exact ih.mul a

namespace Tr
variable (q : Tr f)

def ht (r : ℕ) := (1 - f.t) * (W f.t)^r * q.H
def vt (r : ℕ) := B f.t * (C f.t)^r * q.V
def gt (r : ℕ) := -B f.t * (C f.t)^r * q.L

def vrow (j : Fin m) (r : ℕ) := sample j (Frame.z^(2 * r + 1) * q.vt r)
def grow (j : Fin m) (r : ℕ) := sample j (Frame.z^(2 * r + 3) * q.gt r)

theorem sHt (r : ℕ) : Series f (q.ht r) :=
  (((Series.one _).sub .var).mul ((Series.sW _).pow r)).mul q.sH

theorem sVt (b : 13 ≤ m) (r : ℕ) : Series f (q.vt r) :=
  ((Series.sB _).mul ((Series.sC _).pow r)).mul (q.sV (by omega))

theorem sGt (b : 13 ≤ m) (r : ℕ) : Series f (q.gt r) :=
  ((Series.sB _).neg.mul ((Series.sC _).pow r)).mul (q.sL (by omega))

theorem apHt (hm : 16 ∣ m) (b : 13 ≤ m) (r : ℕ) : Ap f 13 (q.ht r) (hCo r) := by
  have a := Ap.id f 13 [1, -1]
  rw [show peval f.t [1, -1] = 1 - f.t by simp [peval]; ring] at a
  exact (a.mul ((apWt f).pow r)).mul (q.apH (by omega) b)

theorem apVt (hm : 16 ∣ m) (b : 13 ≤ m) (r : ℕ) : Ap f 13 (q.vt r) (vCo r) :=
  ((apB f).mul ((apC f).pow r)).mul (q.apV (by omega) b)

theorem apGt (hm : 16 ∣ m) (b : 13 ≤ m) (r : ℕ) : Ap f 13 (q.gt r) (gCo r) := by
  have a := Ap.id f 13 [-1, 2]
  rw [show peval f.t [-1, 2] = -B f.t by simp [peval, B]; ring] at a
  exact (a.mul ((apC f).pow r)).mul (q.apL (by omega) b)

theorem regV (hm : 16 ∣ m) (b : 13 ≤ m) (j : Fin m) {r : ℕ} (e : 2 * r + 1 < j.val) :
    Regular 2 (q.vrow j r) :=
  (probe_sample f hm b j).pole (q.sVt b r) e

theorem regG (hm : 16 ∣ m) (b : 13 ≤ m) (j : Fin m) {r : ℕ} (e : 2 * r + 3 < j.val) :
    Regular 2 (q.grow j r) :=
  (probe_sample f hm b j).pole (q.sGt b r) e

theorem modV (hm : 16 ∣ m) (b : 13 ≤ m) (j : Fin m) {r : ℕ} (e : 2 * r + 1 < j.val)
    (hr : r < 3) : Modulo 2 5 (q.vrow j r) (vRaw r (m - j.val)) :=
  (probe_sample f hm b j).approx (q.apVt hm b r) e (by omega)

theorem modG (hm : 16 ∣ m) (b : 13 ≤ m) (j : Fin m) {r : ℕ} (e : 2 * r + 3 < j.val)
    (hr : r < 3) : Modulo 2 5 (q.grow j r) (gRaw r (m - j.val)) :=
  (probe_sample f hm b j).approx (q.apGt hm b r) e (by omega)

end Tr
end
end Fault.Arithmetic.Q2

/- The normalized endpoint moments of the transposed H voltage.
   The extra index a shifts by (2z)^a so the recurrence closes at a=6. -/
namespace Fault.Arithmetic.Q2

/-- For each boundary condition store the eight columns of six base-64 digits. -/
def hPacked : ℕ → ℕ
  | 0 => 60715842524685087894982486270331987908146102939829489636328134040223042317779469316
  | 1 => 500308669593005583837909156930840266363777256391032730089987390624653262343704076
  | 2 => 485805710416244461190274244154746416383784830265213814395069302467709470981031480
  | _ => 0

def hTable (r a l : ℕ) : ℤ :=
  if a < 6 then (hPacked r / 64^((l % 8) * 6 + a) % 64 : ℕ) else 0

def hCheck (r a : ℕ) :=
  ((6 * hInit r a - hInit r (a + 1) - hTable r a 0) % 64 == 0) &&
  ((18 * hInit r a - 9 * hInit r (a + 1) + hInit r (a + 2) - hTable r a 1) % 64 == 0) &&
  ((List.range 8).all fun l =>
    ((4 * hTable r a (l + 1) - hTable r (a + 1) (l + 1) - hTable r a l - hTable r a (l + 2)) % 64 == 0))

set_option maxHeartbeats 6000000 in
theorem hCheck_all : ((List.range 3).all fun r =>
    (List.range 6).all fun a => hCheck r a) = true := by decide +kernel

theorem hTable_l (r a l i : ℕ) : hTable r a (l % 8 + i) = hTable r a (l + i) := by
  unfold hTable
  rw [Nat.mod_add_mod]

theorem hData {r a : ℕ} (hr : r < 3) (ha : a < 6) :
    (6 * hInit r a - hInit r (a + 1) - hTable r a 0) % 64 = 0 ∧
    (18 * hInit r a - 9 * hInit r (a + 1) + hInit r (a + 2) - hTable r a 1) % 64 = 0 ∧
    ∀ l, (4 * hTable r a (l + 1) - hTable r (a + 1) (l + 1) - hTable r a l - hTable r a (l + 2)) % 64 = 0 := by
  have c := List.all_eq_true.mp (List.all_eq_true.mp hCheck_all r (List.mem_range.mpr hr))
    a (List.mem_range.mpr ha)
  simp only [hCheck, Bool.and_eq_true, beq_iff_eq] at c
  refine ⟨c.1.1, c.1.2, fun l => ?_⟩
  have h := List.all_eq_true.mp c.2 (l % 8) (List.mem_range.mpr (Nat.mod_lt _ (by decide)))
  have e := hTable_l r a l 0
  simp only [Nat.add_zero] at e
  simpa only [beq_iff_eq, hTable_l, e] using h

variable {R : Type*} [CommRing R]

def stack (x : R) (l : ℕ) := Q x (l + 1) + Q x l

theorem stack_step (x : R) (l : ℕ) :
    stack x (l + 2) = x * stack x (l + 1) - stack x l := by
  unfold stack
  rw [Q2step x (l + 1), Q2step x l]; ring

variable [Algebra ℝ R] (φ : R →ₗ[ℝ] ℝ) (z x : R)

def hv (a : ℕ) := φ (z^a * x)
def hx (a l : ℕ) := φ (z^a * x * stack (4 - 2 * z) l)

theorem lm_num (n : ℕ) [n.AtLeastTwo] (v : R) :
    φ (OfNat.ofNat n * v) = OfNat.ofNat n * φ v := by
  rw [← map_ofNat (algebraMap ℝ R) n, ← Algebra.smul_def, map_smul, smul_eq_mul]

theorem hx0 (a : ℕ) :
    hx φ z x a 0 = 6 * hv φ z x a - 2 * hv φ z x (a + 1) := by
  have h : z^a * x * stack (4 - 2 * z) 0 = 6 * (z^a * x) - 2 * (z^(a + 1) * x) := by
    rw [stack, Q1, Q0, pow_succ]; ring
  rw [hx, h, map_sub, lm_num _ 6, lm_num _ 2]
  rfl

theorem hx1 (a : ℕ) :
    hx φ z x a 1 = 18 * hv φ z x a - 18 * hv φ z x (a + 1) + 4 * hv φ z x (a + 2) := by
  have h : z^a * x * stack (4 - 2 * z) 1 = 18 * (z^a * x) - 18 * (z^(a + 1) * x) + 4 * (z^(a + 2) * x) := by
    rw [stack, Q2step, Q1, Q0, pow_succ _ (a + 1), pow_succ]; ring
  rw [hx, h, map_add, map_sub, lm_num _ 18, lm_num _ 18, lm_num _ 4]
  rfl

theorem hx_step (a l : ℕ) :
    hx φ z x a (l + 2) = 4 * hx φ z x a (l + 1) - 2 * hx φ z x (a + 1) (l + 1) - hx φ z x a l := by
  have h : z^a * x * stack (4 - 2 * z) (l + 2) =
      4 * (z^a * x * stack (4 - 2 * z) (l + 1)) - 2 * (z^(a + 1) * x * stack (4 - 2 * z) (l + 1))-
        z^a * x * stack (4 - 2 * z) l := by
    rw [stack_step, pow_succ]; ring
  rw [hx, h, map_sub, map_sub, lm_num _ 4, lm_num _ 2]
  rfl

theorem hx_reg (b : ℕ) (h : ∀ a < b, Regular 2 (hv φ z x a)) (a l : ℕ)
    (e : a + l + 1 < b) : Regular 2 (hx φ z x a l) := by
  induction l using twoStep generalizing a with
  | z =>
    rw [hx0]
    have k : Regular 2 6 := by simpa using Regular.nat 2 6
    exact (k.mul (h _ (by omega))).sub (regular2.mul (h _ (by omega)))
  | s =>
    rw [hx1]
    have k : Regular 2 18 := by simpa using Regular.nat 2 18
    have t : Regular 2 4 := by simpa using Regular.nat 2 4
    exact ((k.mul (h _ (by omega))).sub (k.mul (h _ (by omega)))).add
      (t.mul (h _ (by omega)))
  | h l u v =>
    rw [hx_step]
    have t : Regular 2 4 := by simpa using Regular.nat 2 4
    exact ((t.mul (v _ (by omega))).sub (regular2.mul (v _ (by omega)))).sub (u _ (by omega))

end Fault.Arithmetic.Q2

noncomputable section
namespace Fault.Arithmetic.Q2

theorem mod_num (k n : ℕ) [n.AtLeastTwo] :
    Modulo 2 k (OfNat.ofNat n : ℝ) (OfNat.ofNat n) := by
  simpa only [Int.cast_ofNat] using Modulo.int 2 k (OfNat.ofNat n)

theorem mod_weight {x : ℝ} {r : ℤ} (a : ℕ) (h : Modulo 2 6 x r) :
    Modulo 2 6 (2^a * x) (2^a * r) := by
  have e := (Modulo.int 2 6 ((2 : ℤ)^a)).mul h
  simpa only [Int.cast_pow, Int.cast_ofNat] using e

theorem mod_heavy {x : ℝ} {a : ℕ} (ha : 6 ≤ a) (h : Regular 2 x) :
    Modulo 2 6 (2^a * x) 0 := by
  refine ⟨_, (regular2.pow (a - 6)).mul h, ?_⟩
  rw [Int.cast_zero, Nat.cast_ofNat, zero_add, ← mul_assoc, ← pow_add, Nat.add_sub_of_le ha]

section
variable {R : Type*} [CommRing R] [Algebra ℝ R] (φ : R →ₗ[ℝ] ℝ) (z x : R)

theorem hx_mod {r : ℕ} (hr : r < 3) (b : ℕ) (h : ∀ a < b, Regular 2 (hv φ z x a))
    (g : ∀ a, a < 6 → 2 * r + a < b → Modulo 2 6 (hv φ z x (2 * r + a)) (hRaw r a))
    (a l : ℕ) (e : 2 * r + a + l + 1 < b) :
    Modulo 2 6 (2^a * hx φ z x (2 * r + a) l) (hTable r a l) := by
  have v : ∀ a, 2 * r + a < b → Modulo 2 6 (2^a * hv φ z x (2 * r + a)) (hInit r a) := by
    intro a ha
    rw [hInit]
    split
    · exact mod_weight _ (g _ (by omega) ha)
    · exact mod_heavy (by omega) (h _ ha)
  have big (a l : ℕ) (ha : 6 ≤ a) (e : 2 * r + a + l + 1 < b) :
      Modulo 2 6 (2^a * hx φ z x (2 * r + a) l) (hTable r a l) := by
    rw [hTable, if_neg (by omega)]
    exact mod_heavy ha (hx_reg φ z x b h _ _ e)
  induction l using twoStep generalizing a with
  | z =>
    by_cases ha : a < 6
    · have q := ((mod_num 6 6).mul (v a (by omega))).sub (v (a + 1) (by omega))
      rw [hx0, show (2 : ℝ)^a * (6 * hv φ z x (2 * r + a) - 2 * hv φ z x (2 * r + a + 1)) =
        6 * (2^a * hv φ z x (2 * r + a)) - 2^(a + 1) * hv φ z x (2 * r + (a + 1)) by
        rw [← Nat.add_assoc, pow_succ]; ring]
      exact q.changeInt (Int.dvd_of_emod_eq_zero (hData hr ha).1)
    exact big _ _ (by omega) e
  | s =>
    by_cases ha : a < 6
    · have q := (((mod_num 6 18).mul (v a (by omega))).sub
        ((mod_num 6 9).mul (v (a + 1) (by omega)))).add (v (a + 2) (by omega))
      rw [hx1, show (2 : ℝ)^a * (18 * hv φ z x (2 * r + a) - 18 * hv φ z x (2 * r + a + 1)+
        4 * hv φ z x (2 * r + a + 2)) = 18 * (2^a * hv φ z x (2 * r + a))-
        9 * (2^(a + 1) * hv φ z x (2 * r + (a + 1))) + 2^(a + 2) * hv φ z x (2 * r + (a + 2)) by
        rw [← Nat.add_assoc, ← Nat.add_assoc, pow_succ _ (a + 1), pow_succ]; ring]
      exact q.changeInt (Int.dvd_of_emod_eq_zero (hData hr ha).2.1)
    exact big _ _ (by omega) e
  | h l u w =>
    by_cases ha : a < 6
    · have q := (((mod_num 6 4).mul (w a (by omega))).sub
        (w (a + 1) (by omega))).sub (u a (by omega))
      rw [hx_step, show (2 : ℝ)^a * (4 * hx φ z x (2 * r + a) (l + 1) - 2 * hx φ z x (2 * r + a + 1) (l + 1)-
        hx φ z x (2 * r + a) l) = 4 * (2^a * hx φ z x (2 * r + a) (l + 1))-
        2^(a + 1) * hx φ z x (2 * r + (a + 1)) (l + 1) - 2^a * hx φ z x (2 * r + a) l by
        rw [← Nat.add_assoc, pow_succ]; ring]
      exact q.changeInt (Int.dvd_of_emod_eq_zero ((hData hr ha).2.2 l))
    exact big _ _ (by omega) e
end

namespace Tr
variable {m : ℕ} {f : Frame m} (q : Tr f)

def hrow (hp : 13 ≤ m) (l r : ℕ) := hx (theta hp) Frame.z (q.ht r) (2 * r) l

theorem regH (hm : 16 ∣ m) (hp : 13 ≤ m) {r l : ℕ} (e : 2 * r + l + 1 < m - 2) :
    Regular 2 (q.hrow hp l r) :=
  hx_reg _ _ _ (m - 2) (fun _ a => (probe_pair f hm hp).pole (q.sHt r) a) _ _ e

theorem modH (hm : 16 ∣ m) (hp : 13 ≤ m) {r l : ℕ} (e : 2 * r + l + 1 < m - 2) (hr : r < 3) :
    Modulo 2 6 (q.hrow hp l r) (hTable r 0 l) := by
  have v := hx_mod (theta hp) Frame.z (q.ht r) hr (m - 2)
    (fun _ a => (probe_pair f hm hp).pole (q.sHt r) a)
    (fun a ha b => (probe_pair f hm hp).approx (q.apHt hm hp r) b (by omega))
    0 l (by omega)
  rw [pow_zero, one_mul, Nat.add_zero] at v
  exact v

end Tr
end Fault.Arithmetic.Q2

namespace Fault.Arithmetic.Q2

variable {k b : ℕ} {y : ℕ → ℝ} {r : ℕ → ℤ}

def weighted (k : ℕ) (y : ℕ → ℝ) := ∑ i ∈ Finset.range k, α k i * y i

structure Rows (k b : ℕ) (y : ℕ → ℝ) (r : ℕ → ℤ) : Prop where
  reg : ∀ i < k, Regular 2 (y i)
  res : ∀ i < k, i < 3 → Modulo 2 b (y i) (r i)

theorem mod_mul_zero {x y : ℝ} (h : Modulo 2 b x 0) (a : Regular 2 y) :
    Modulo 2 b (x * y) 0 := by
  obtain ⟨z, hz, e⟩ := h
  refine ⟨_, hz.mul a, ?_⟩
  rw [e, Int.cast_zero]; ring

theorem mod_range {n : ℕ} {g : ℕ → ℝ} (hn : n ≤ k)
    (h : ∀ i, n ≤ i → i < k → Modulo 2 b (g i) 0)
    {s : ℤ} (a : Modulo 2 b (∑ i ∈ Finset.range n, g i) s) :
    Modulo 2 b (∑ i ∈ Finset.range k, g i) s := by
  have aux : ∀ l, n ≤ l → l ≤ k → Modulo 2 b (∑ i ∈ Finset.range l, g i) s := by
    intro l hl
    induction l, hl using Nat.le_induction with
    | base => exact fun _ => a
    | succ l e ih =>
      intro p
      rw [Finset.sum_range_succ]
      simpa only [add_zero] using (ih (by omega)).add (h l e p)
  exact aux k hn le_rfl

theorem α2_mod (k i : ℕ) (h : 2 ≤ i) : Modulo 2 2 (α k i) 0 := by
  obtain ⟨u, a, e⟩ := α_four k i h
  exact ⟨_, a, by rw [e]; norm_num⟩

theorem α6_mod (hk : k % 2 = 1) (i : ℕ) (h : 3 ≤ i) : Modulo 2 6 (α k i) 0 := by
  obtain ⟨u, a, e⟩ := α_six hk i h
  exact ⟨_, a, by rw [e]; norm_num⟩

theorem Rows.even (a : Rows k b y r) (hb : 2 ≤ b) (hp : 1 ≤ k) (hk : k % 2 = 0) :
    Modulo 2 2 (weighted k y) (r 0 + 2 * r 1) := by
  apply mod_range (n := 2) (by omega)
  · intro i hi h
    exact mod_mul_zero (α2_mod k i hi) (a.reg _ h)
  rw [Finset.sum_range_succ, Finset.sum_range_one, α_zero, one_mul]
  exact ((a.res _ (by omega) (by decide)).weaken hb).add
    ((α_even hk).mul ((a.res _ (by omega) (by decide)).weaken hb))

theorem mod_multiple {x : ℝ} {s : ℤ} {n : ℕ} [n.AtLeastTwo] (h : Modulo 2 b x s)
    (d : (2 : ℤ)^b ∣ OfNat.ofNat n * s) :
    Modulo 2 b (OfNat.ofNat n * x) 0 :=
  ((mod_num b n).mul h).changeInt (by rwa [sub_zero])

theorem Rows.odd (a : Rows k b y r) (hb : b ≤ 6) (hk : k % 2 = 1)
    (d : (2 : ℤ)^b ∣ 16 * (r 1 + r 2)) (e : (2 : ℤ)^b ∣ 32 * r 2) :
    Modulo 2 b (weighted k y) (r 0) := by
  by_cases h1 : k = 1
  · subst k
    rw [weighted, Finset.sum_range_one, α_zero, one_mul]
    exact a.res 0 (by decide) (by decide)
  apply mod_range (n := 3) (by omega)
  · intro i hi h
    exact mod_mul_zero ((α6_mod hk i hi).weaken hb) (a.reg _ h)
  obtain ⟨u, v, hu, hv, p, q⟩ := α_odd hk
  have c := mod_multiple (n := 16)
    ((a.res 1 (by omega) (by decide)).add (a.res 2 (by omega) (by decide))) d
  have z := mod_multiple (n := 32) (a.res 2 (by omega) (by decide)) e
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
    α_zero, p, q, one_mul, show y 0 + 16 * u * y 1 + (16 * u + 32 * v) * y 2 =
      y 0 + 16 * (y 1 + y 2) * u + 32 * y 2 * v by ring]
  simpa only [add_zero] using ((a.res 0 (by omega) (by decide)).add
    (mod_mul_zero c hu)).add (mod_mul_zero z hv)

end Fault.Arithmetic.Q2

namespace Fault.Arithmetic.Q2

def hR (l r : ℕ) := hTable r 0 l
def gR (l r : ℕ) := gRaw r (l + 1)
def vR (l r : ℕ) := vRaw r (l + 1)

def RowData (l : ℕ) : Prop :=
  ((hR l 0 + 2 * hR l 1) % 4 = 0) ∧
  ((gR l 0 + 2 * gR l 1) % 4 = 2) ∧
  ((16 * (hR l 1 + hR l 2)) % 64 = 0) ∧
  ((32 * hR l 2) % 64 = 0) ∧
  ((16 * (vR l 1 + vR l 2)) % 32 = 0) ∧
  ((16 * (gR l 1 + gR l 2)) % 32 = 0) ∧
  (hR l 0 % 4 = 0) ∧
  (gR l 0 % 32 = 0 →
    ((hR l 0 % 64 = 4 ∧ vR l 0 % 32 = 20) ∨ (hR l 0 % 64 = 60 ∧ vR l 0 % 32 = 18) ∨
     (hR l 0 % 64 = 60 ∧ vR l 0 % 32 = 14) ∨ (hR l 0 % 64 = 4 ∧ vR l 0 % 32 = 12)))

instance (l : ℕ) : Decidable (RowData l) := by unfold RowData; infer_instance

set_option maxHeartbeats 6000000 in
theorem row_check : ((List.range 32).all fun l => decide (RowData l)) = true :=
  by decide +kernel

theorem row_data (l : ℕ) : RowData l := by
  have h : RowData (l % 32) := of_decide_eq_true (List.all_eq_true.mp row_check (l % 32)
    (List.mem_range.mpr (Nat.mod_lt _ (by decide))))
  have a : hR (l % 32) = hR l := by
    funext r; unfold hR hTable; rw [show l % 32 % 8 = l % 8 by omega]
  have b : gR (l % 32) = gR l := by
    funext r; unfold gR gRaw; rw [Nat.mod_add_mod]
  have c : vR (l % 32) = vR l := by
    funext r; unfold vR vRaw; rw [Nat.mod_add_mod]
  unfold RowData at h ⊢
  rw [a, b, c] at h
  exact h

/- The scalar inequalities needed after computing the signed row residues. -/

variable {H V T c : ℝ} {m i j : ℕ}

theorem mul16 (hm : 16 ∣ m) : Regular 2 ((m : ℝ) / 16) := by
  obtain ⟨d, rfl⟩ := hm
  simpa [show (16 : ℝ) ≠ 0 by norm_num] using
    (show Regular 2 (((16 * d : ℕ) : ℝ) / 16) from by
      convert Regular.nat 2 d using 1
      push_cast; ring)

theorem lowerSafe (hm : 16 ∣ m) (hp : 16 ≤ m) (hi : 1 ≤ i)
    (a : Regular 2 (H / i)) (b : Regular 2 (V / (m * i : ℝ)))
    (g : Regular 2 (16 / (4 * m * T / i))) :
    Safe (H / T) (V / T) := by
  have im : (i : ℝ) ≠ 0 := by exact_mod_cast (show i ≠ 0 by omega)
  have mm : (m : ℝ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
  constructor
  · refine ⟨_, ((mul16 hm).mul a).mul g, ?_⟩
    norm_num
    by_cases ht : T = 0
    · simp [ht]
    field_simp; ring
  · refine ⟨_, (((mul16 hm).mul b).mul g).mul (Regular.nat 2 m), ?_⟩
    norm_num
    by_cases ht : T = 0
    · simp [ht]
    field_simp; ring

theorem lowerHidden (hm : 16 ∣ m) (hp : 16 ≤ m) (hi : 1 ≤ i)
    (a : Regular 2 (H / i)) (b : Regular 2 (V / (m * i : ℝ)))
    (g : Regular 2 (2 / (4 * m * T / i))) :
    Hidden (2 * m) (H / T) (V / T) := by
  have im : (i : ℝ) ≠ 0 := by exact_mod_cast (show i ≠ 0 by omega)
  have mm : (m : ℝ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
  constructor
  · refine ⟨_, ((mul16 hm).mul a).mul g, ?_⟩
    norm_num
    by_cases ht : T = 0
    · simp [ht]
    field_simp; ring
  · refine ⟨2^2 * ((m : ℝ) / 16 * (V / (m * i : ℝ)) * (2 / (4 * m * T / i)) * 2), ?_,
        Or.inl (Modulo.ofRegular ((((mul16 hm).mul b).mul g).mul (by simpa using Regular.nat 2 2)) _)⟩
    by_cases ht : T = 0
    · simp [ht]
    field_simp; ring

theorem lowerThin (hp : 16 ≤ m) (hi : 1 ≤ i)
    {r s z : ℤ} (a : Modulo 2 4 (H / i) r) (b : Modulo 2 5 (V / (m * i : ℝ)) (2 * s))
    (o : r % 2 = 1) (d : (2 : ℤ)^4 ∣ s - z * r)
    (f : z = 6 ∨ z = -6 ∨ z = 7 ∨ z = -7) :
    Thin (2 * m) (H / T) (V / T) := by
  have im : (i : ℝ) ≠ 0 := by exact_mod_cast (show i ≠ 0 by omega)
  have mm : (m : ℝ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
  have hu := a.odd o
  have hh : H ≠ 0 := by
    intro e
    exact hu.unit_inv.1 (by simp [e])
  refine ⟨_, z, b.divideTwo.cancel2 a hu z d, f, ?_⟩
  by_cases ht : T = 0
  · simp [ht]
  field_simp; ring

theorem lowerDossier (hm : 16 ∣ m) (hp : 16 ≤ m) (hi : 1 ≤ i)
    (a : Regular 2 (H / i)) (b : Regular 2 (V / (m * i : ℝ)))
    (g : Regular 2 (4 * m * T / i))
    (u : i % 4 = 2 ∨ Modulo 2 2 (4 * m * T / i) 2)
    (v : i % 4 = 2 → Modulo 2 5 (4 * m * T / i) 0 → Thin (2 * m) (H / T) (V / T)) :
    Dossier m (2 * m) c i j (H / T) (V / T) := by
  rcases u with u | u
  · by_cases f : Modulo 2 5 (4 * m * T / i) 0
    · exact Or.inr ⟨v u f, u⟩
    have t : Regular 2 (16 / (4 * m * T / i)) := by simpa [show (2 : ℝ)^4 = 16 by norm_num] using g.inv_bound (k := 4) f
    refine Or.inl ⟨Or.inl (lowerSafe hm hp hi a b t), ?_⟩
    intro mis
    unfold Miss at mis
    omega
  · have v : Regular 2 (2 / (4 * m * T / i)) := by
      simpa using g.inv_bound (k := 1) (fun e => u.impossible e (by decide))
    have w : Regular 2 (16 / (4 * m * T / i)) := by
      convert (Regular.nat 2 8).mul v using 1
      push_cast; ring
    exact Or.inl ⟨Or.inl (lowerSafe hm hp hi a b w),
      fun _ => Or.inl (lowerHidden hm hp hi a b v)⟩

def Bits (w : ℝ) := Modulo 2 2 w 0 ∨ ∃ r, Modulo 2 4 w r ∧
  (r = 1 ∨ r = -1 ∨ r = 3 ∨ r = -3)

theorem bits0 {z : ℝ} (v : Modulo 2 6 (4 * V) 0)
    (g : Regular 2 (16 / z)) : Bits (4 * V / z) := by
  left
  refine ⟨_, v.div_regular.mul g, ?_⟩
  norm_num; ring

theorem bits4 {z : ℝ} (v : Modulo 2 2 (4 * V) 0)
    (g : Modulo 2 1 z 1) : Bits (4 * V / z) :=
  by
    left
    refine ⟨_, v.div_regular.mul g.unit_inv.2, ?_⟩
    norm_num; ring

theorem bitsQuot {z : ℝ} {r s l : ℤ}
    (v : Modulo 2 4 (4 * V) r) (g : Modulo 2 4 z s) (os : s % 2 = 1)
    (d : (2 : ℤ)^4 ∣ r - l * s)
    (f : l = 1 ∨ l = -1 ∨ l = 3 ∨ l = -3) : Bits (4 * V / z) :=
  Or.inr ⟨l, v.cancel2 g (g.odd os) l d, f⟩

theorem bitsQuot4 {z : ℝ} {r l : ℤ}
    (v : Modulo 2 4 V r) (g : Modulo 2 6 z (-4))
    (d : (2 : ℤ)^4 ∣ r - l * (-1))
    (f : l = 1 ∨ l = -1 ∨ l = 3 ∨ l = -3) : Bits (4 * V / z) := by
  have u : Modulo 2 4 (z / 4) (-1) := by
    have h : Modulo 2 5 (z / 2) (2 * (-1)) := g.divideTwo
    convert h.divideTwo using 1; ring
  right
  refine ⟨l, ?_, f⟩
  convert v.cancel2 u (u.odd (by decide)) l d using 1
  rw [div_div_eq_mul_div, mul_comm]

theorem regularUpper {x : ℝ} (hm : 16 ∣ m) (hp : 16 ≤ m)
    (a : Regular 2 (16 * x / (16 * m * T))) : Modulo 2 4 (x / T) 0 := by
  have mm : (m : ℝ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
  refine ⟨_, (mul16 hm).mul a, ?_⟩
  norm_num
  by_cases ht : T = 0
  · simp [ht]
  field_simp; ring

theorem upperDossier (hm : 16 ∣ m) (hp : 16 ≤ m)
    (a : Regular 2 (4 * H)) (b : Regular 2 (4 * V))
    (g : Regular 2 (16 * m * T))
    (s : ¬Modulo 2 5 (16 * m * T) 0)
    (d : (Regular 2 H ∧ Regular 2 V) ∨ ¬Modulo 2 3 (16 * m * T) 0)
    (p : Miss m i j → Regular 2 (8 * H / (16 * m * T)))
    (v : Miss m i j → Bits (4 * V / (16 * m * T))) :
    Dossier m (2 * m) c i j (H / T) (V / T) := by
  have z : ∀ x : ℝ, Regular 2 (4 * x) → ((Regular 2 H ∧ Regular 2 V) → Regular 2 x) →
      Modulo 2 4 (x / T) 0 := by
    intro x hx u
    apply regularUpper hm hp
    rcases d with d|d
    · convert (u d).mul (g.inv_bound (k := 4) s) using 1; ring
    · convert hx.mul (g.inv_bound (k := 2) d) using 1; ring
  have x := z H a And.left
  have y := z V b And.right
  refine Or.inl ⟨Or.inl ⟨x.weaken (by decide), y.weaken (by decide)⟩, ?_⟩
  intro m0
  refine Or.inl ⟨⟨_, (mul16 hm).mul (p m0), ?_⟩, _, ?_, v m0⟩
  · have mm : (m : ℝ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
    norm_num
    by_cases ht : T = 0
    · simp [ht]
    field_simp; ring
  have mm : (m : ℝ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
  by_cases ht : T = 0
  · simp [ht]
  field_simp; ring

theorem cornerDossier {Hs Vs Ts : Columns} (q : Quarter m Hs Vs Ts)
    (a : Modulo 2 1 (4 * Hs 1 0) 1) (b : Modulo 2 1 (4 * Vs 1 0) 1) :
    Dossier m (2 * m) (Hs 1 0 / Ts 1 0) 1 0 (Hs 1 0 / Ts 1 0) (Vs 1 0 / Ts 1 0) := by
  obtain ⟨t, f, g, h⟩ := q.corner
  have c : Corner (Hs 1 0 / Ts 1 0) (Hs 1 0 / Ts 1 0) (Vs 1 0 / Ts 1 0) := by
    rw [t, show Hs 1 0 / (1 / 4) = 4 * Hs 1 0 by ring,
      show Vs 1 0 / (1 / 4) = 4 * Vs 1 0 by ring, Corner, abs_of_pos (by linarith : 0 < 4 * Vs 1 0)]
    exact ⟨rfl, by linarith, by linarith, a, b⟩
  exact Or.inl ⟨Or.inr c, fun _ => Or.inr c⟩

end Fault.Arithmetic.Q2

namespace Fault.Arithmetic.Q2

variable {m k i j l : ℕ} {H V T c : ℝ}

theorem row_Hreg {x : ℝ} (a : Modulo 2 2 (-4 * x) 0) : Regular 2 x := by
  obtain ⟨u, h, e⟩ := a
  norm_num at e
  rw [show x = -u by linarith]
  exact h.neg

theorem row_Hmod {x : ℝ} {r s : ℤ} (a : Modulo 2 6 (-4 * x) r)
    (e : 64 ∣ r + 4 * s) : Modulo 2 4 x s := by
  have b : Modulo 2 6 (-4 * x) (-4 * s) := a.changeInt (by norm_num; simpa [sub_neg_eq_add] using e)
  obtain ⟨u, h, q⟩ := b
  refine ⟨_, h.neg, ?_⟩
  norm_num at q ⊢; linarith

theorem rows_thin (hp : 16 ≤ m) (hi : 1 ≤ i)
    (a : Modulo 2 6 (-4 * (H / i)) (hR l 0))
    (b : Modulo 2 5 (V / (m * i : ℝ)) (vR l 0))
    (g : Modulo 2 5 (4 * m * T / i) (gR l 0))
    (g0 : Modulo 2 5 (4 * m * T / i) 0) :
    Thin (2 * m) (H / T) (V / T) := by
  have e : gR l 0 % 32 = 0 := by
    apply Int.emod_eq_zero_of_dvd
    simpa using g.unique g0
  obtain ⟨_, _, _, _, _, _, _, d⟩ := row_data l
  rcases d e with ⟨u, v⟩|⟨u, v⟩|⟨u, v⟩|⟨u, v⟩
  · exact lowerThin (s := 10) (r := -1) (z := 6) hp hi
      (row_Hmod a (by omega)) (b.changeInt (by norm_num; omega)) (by decide)
      (by decide) (by decide)
  · exact lowerThin (s := 9) (r := 1) (z := -7) hp hi
      (row_Hmod a (by omega)) (b.changeInt (by norm_num; omega)) (by decide)
      (by decide) (by decide)
  · exact lowerThin (s := 7) (r := 1) (z := 7) hp hi
      (row_Hmod a (by omega)) (b.changeInt (by norm_num; omega)) (by decide)
      (by decide) (by decide)
  · exact lowerThin (s := 6) (r := -1) (z := -6) hp hi
      (row_Hmod a (by omega)) (b.changeInt (by norm_num; omega)) (by decide)
      (by decide) (by decide)

theorem rows_dossier (hm : 16 ∣ m) (hp : 16 ≤ m) (hi : 1 ≤ i) (ik : i = 2 * k)
    {h v g : ℕ → ℝ}
    (rh : Rows k 6 h (hR l)) (rv : Rows k 5 v (vR l)) (rg : Rows k 5 g (gR l))
    (eh : weighted k h = -4 * (H / i)) (ev : weighted k v = V / (m * i : ℝ))
    (eg : weighted k g = 4 * m * T / i) :
    Dossier m (2 * m) c i j (H / T) (V / T) := by
  obtain ⟨a, b, d, e, p, q, r, _⟩ := row_data l
  rcases (show k % 2 = 0 ∨ k % 2 = 1 by omega) with u|u
  · have ch := rh.even (by decide) (by omega) u
    have cv := rv.even (by decide) (by omega) u
    have cg := rg.even (by decide) (by omega) u
    rw [eh] at ch
    rw [ev] at cv
    rw [eg] at cg
    have z : Modulo 2 2 (4 * m * T / i) 2 := cg.changeInt (by norm_num; omega)
    exact lowerDossier hm hp hi (row_Hreg (ch.changeInt (by norm_num; omega)))
      cv.regular z.regular (Or.inr z) (fun _ => by omega)
  · have ch := rh.odd (by decide) u (Int.dvd_of_emod_eq_zero d) (Int.dvd_of_emod_eq_zero e)
    have cv := rv.odd (by decide) u (Int.dvd_of_emod_eq_zero p) (dvd_mul_right _ _)
    have cg := rg.odd (by decide) u (Int.dvd_of_emod_eq_zero q) (dvd_mul_right _ _)
    rw [eh] at ch
    rw [ev] at cv
    rw [eg] at cg
    exact lowerDossier hm hp hi
      (row_Hreg ((ch.weaken (by decide : 2 ≤ 6)).changeInt (by norm_num; omega)))
      cv.regular cg.regular (Or.inl (by omega)) (fun _ => rows_thin hp hi ch cv cg)

namespace Tr
variable {f : Frame m} (q : Tr f)

theorem rowH (hm : 16 ∣ m) (hp : 13 ≤ m) (e : 2 * k + l + 1 < m) :
    Rows k 6 (q.hrow hp l) (hR l) :=
  ⟨fun _ _ => q.regH hm hp (by omega), fun _ _ h => q.modH hm hp (by omega) h⟩

theorem rowV (hm : 16 ∣ m) (hp : 13 ≤ m) (j : Fin m) (e : 2 * k + 2 ≤ j.val)
    (el : m - j.val = l + 1) : Rows k 5 (q.vrow j) (vR l) := by
  refine ⟨fun _ _ => q.regV hm hp j (by omega), ?_⟩
  intro r hr h
  unfold vR
  rw [← el]
  exact q.modV hm hp j (by omega) h

theorem rowG (hm : 16 ∣ m) (hp : 13 ≤ m) (j : Fin m) (e : 2 * k + 2 ≤ j.val)
    (el : m - j.val = l + 1) : Rows k 5 (q.grow j) (gR l) := by
  refine ⟨fun _ _ => q.regG hm hp j (by omega), ?_⟩
  intro r hr h
  unfold gR
  rw [← el]
  exact q.modG hm hp j (by omega) h

end Tr
end Fault.Arithmetic.Q2
