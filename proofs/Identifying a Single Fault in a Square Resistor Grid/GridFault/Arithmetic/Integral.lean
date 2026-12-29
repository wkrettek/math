import GridFault.Parity.Residues
import Mathlib.Data.Nat.Prime.Int
import Mathlib.Data.ZMod.Basic

/-!
# Integral obstructions and characters on the doubled lattice
-/

noncomputable section

/- Detecting p-integrality by homogeneous equations over a field. No lifting theorem is used. -/
namespace Fault.Arithmetic

open Finset

variable {p : ℕ} {x y : ℝ} {r : ℤ}

theorem Regular.sum {ι : Type} (s : Finset ι) {f : ι → ℝ}
    (a : ∀ i ∈ s, Regular p (f i)) : Regular p (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [sum_empty]; exact Regular.zero _
  | @insert i s h ih =>
    rw [sum_insert h]
    exact (a i (mem_insert_self ..)).add (ih fun j hj => a _ (mem_insert_of_mem hj))

theorem Regular.cancel (hp : p.Prime) (hr : ¬ (p : ℤ) ∣ r) (a : Regular p (r * x)) :
    Regular p x := by
  obtain ⟨u, v, h, e⟩ := a
  refine ⟨u, v * r, ?_, ?_⟩
  · rw [Int.natAbs_mul]
    exact h.mul_right (hp.coprime_iff_not_dvd.mpr (mt Int.natCast_dvd.mpr hr))
  · rw [Int.cast_mul, mul_assoc, e]

theorem Regular.inv_int (hp : p.Prime) (hr : ¬ (p : ℤ) ∣ r) :
    Regular p ((r : ℝ)⁻¹) := by
  have he : (r : ℝ) ≠ 0 := by exact_mod_cast (show r ≠ 0 from fun e => hr (e ▸ dvd_zero _))
  apply Regular.cancel hp hr
  rw [mul_inv_cancel₀ he]
  exact Regular.one _

variable {I K : Type} [Fintype I] [Field K]

def form (x : I → K) (a : I → ℤ) : K := ∑ i, (a i : K) * x i

def Null (p : ℕ) (x : I → ℝ) (v : I → K) :=
  ∀ a, Regular p (form x a) → form v a = 0

theorem form_sub (x : I → K) (a b : I → ℤ) (j : I) :
    form x (fun i => a j * b i - b j * a i) =
    (a j : K) * form x b - (b j : K) * form x a := by
  simp only [form, Int.cast_sub, Int.cast_mul, sub_mul, mul_assoc, sum_sub_distrib, mul_sum]

def spike [DecidableEq I] (j : I) (c : K) (i : I) := if j = i then c else 0

theorem form_spike [DecidableEq I] (a : I → ℤ) (j : I) (c : K) :
    form (spike j c) a = (a j : K) * c := by
  simp [form, spike, mul_ite]

theorem form_drop [DecidableEq I] (x : I → K) (a : I → ℤ) (j : I) :
    form (fun i => x i - spike j (x j) i) a = form x a - (a j : K) * x j := by
  unfold form
  simp only [mul_sub, sum_sub_distrib]
  rw [← form_spike a j (x j)]
  rfl

end Fault.Arithmetic

/- Eliminate one coordinate at a time, using only pivots which are units at p. -/
namespace Fault.Arithmetic

open Finset

variable {p : ℕ} {I K : Type} [Fintype I] [Field K]

def point [DecidableEq I] (j i : I) : ℤ := if j = i then 1 else 0

theorem form_point [DecidableEq I] (x : I → K) (j : I) :
    form x (point j) = x j := by
  simp [form, point, ite_mul]

theorem Null.zero {x : I → ℝ} {v : I → K} (h : Null p x v) {i : I} (q : Regular p (x i)) :
    v i = 0 := by
  classical
  rw [← form_point v i]
  exact h _ (by rwa [form_point])

private theorem pivot [DecidableEq I] (v : I → K) (a b : I → ℤ) (j : I) :
    form (fun i => (a j : K) * v i - spike j (form v a) i) b =
      (a j : K) * form v b - (b j : K) * form v a := by
  conv_rhs => rw [← form_spike b j (form v a)]
  simp only [form, mul_sub, sum_sub_distrib, mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by ring

variable [CharP K p]

private theorem integral_on (hp : p.Prime) (s : Finset I) (x : I → ℝ)
    (cover : ∀ i, i ∉ s → x i = 0)
    (h : ∀ v : I → K, Null p x v → ∀ i, v i = 0) :
    ∀ i, Regular p (x i) := by
  classical
  induction s using Finset.induction_on generalizing x with
  | empty =>
    intro i
    rw [cover i (by simp)]
    exact Regular.zero _
  | @insert j s hj ih =>
    have ex : ∃ a, Regular p (form x a) ∧ (a j : K) ≠ 0 := by
      by_contra hn
      have w : Null p x (spike j (1 : K)) := by
        intro b hb
        have u : (b j : K) = 0 := by by_contra g; exact hn ⟨b, hb, g⟩
        rw [form_spike, u, zero_mul]
      exact one_ne_zero (by simpa [spike] using h _ w j : (1 : K) = 0)
    obtain ⟨a, ha, c⟩ := ex
    let y := fun i => x i - spike j (x j) i
    have z : y j = 0 := by simp [y, spike]
    have g : ∀ i, Regular p (y i) := by
      apply ih
      · intro i hi
        by_cases eq : j = i
        · exact eq ▸ z
        · simp [y, spike, eq, cover i (by simp [hi, Ne.symm eq])]
      intro v hv i
      have w : Null p x (fun l => (a j : K) * v l - spike j (form v a) l) := by
        intro b hb
        rw [pivot, ← form_sub]
        apply hv
        unfold y
        rw [form_drop, form_sub, mul_comm (b j) (a j), sub_self, Int.cast_zero, zero_mul, sub_zero]
        exact ((Regular.int p _).mul hb).sub ((Regular.int p _).mul ha)
      by_cases eq : j = i
      · subst i
        exact hv.zero (by rw [z]; exact Regular.zero _)
      · have q := h _ w i
        simp only [spike, if_neg eq, sub_zero] at q
        exact (mul_eq_zero.mp q).resolve_left c
    intro i
    by_cases eq : j = i
    · subst i
      apply Regular.cancel hp (mt (CharP.intCast_eq_zero_iff K p (a j)).mpr c)
      have u : Regular p (form y a) := Regular.sum _ fun k _ =>
        (Regular.int p _).mul (g k)
      unfold y at u
      rw [form_drop] at u
      simpa only [sub_sub_cancel] using ha.sub u
    · simpa [y, spike, eq] using g i

theorem integral_of_null (hp : p.Prime) (x : I → ℝ)
    (h : ∀ v : I → K, Null p x v → ∀ i, v i = 0) :
    ∀ i, Regular p (x i) :=
  integral_on hp univ x (by simp) h

end Fault.Arithmetic

/- A finite system of integral linear relations can be tested in characteristic p. -/
namespace Fault.Lattice

open Arithmetic Finset

variable {I K : Type} [Fintype I] [Field K] {p : ℕ}
    {x : I → ℝ} {v : I → K} {a b : ℝ} {c d : K}

/-- Two evaluations of the same integral linear form. -/
def Twin (x : I → ℝ) (v : I → K) (a : ℝ) (b : K) :=
  ∃ z, form x z = a ∧ form v z = b

theorem Twin.base (x : I → ℝ) (v : I → K) (i : I) : Twin x v (x i) (v i) := by
  classical
  exact ⟨point i, form_point x i, form_point v i⟩

theorem Twin.zero (x : I → ℝ) (v : I → K) : Twin x v 0 0 :=
  ⟨fun _ => 0, by simp [form], by simp [form]⟩

theorem Twin.vanish (h : Twin x v a c) (z : Null p x v) (l : Regular p a) : c = 0 := by
  obtain ⟨r, rfl, rfl⟩ := h
  exact z _ l

theorem Twin.add (h : Twin x v a c) (g : Twin x v b d) :
    Twin x v (a + b) (c + d) := by
  obtain ⟨r, rfl, rfl⟩ := h
  obtain ⟨s, rfl, rfl⟩ := g
  exact ⟨fun i => r i + s i, by simp [form, add_mul, sum_add_distrib],
    by simp [form, add_mul, sum_add_distrib]⟩

theorem Twin.sub (h : Twin x v a c) (g : Twin x v b d) :
    Twin x v (a - b) (c - d) := by
  obtain ⟨r, rfl, rfl⟩ := h
  obtain ⟨s, rfl, rfl⟩ := g
  exact ⟨fun i => r i - s i, by simp [form, sub_mul, sum_sub_distrib],
    by simp [form, sub_mul, sum_sub_distrib]⟩

theorem Twin.four (h : Twin x v a c) : Twin x v (4 * a) (4 * c) := by
  rw [show 4 * a = a + a + (a + a) by ring, show 4 * c = c + c + (c + c) by ring]
  exact (h.add h).add (h.add h)

theorem Twin.sum {J : Type} {f : J → ℝ} {g : J → K} (s : Finset J)
    (h : ∀ j, Twin x v (f j) (g j)) : Twin x v (∑ j ∈ s, f j) (∑ j ∈ s, g j) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [sum_empty, sum_empty]; exact Twin.zero _ _
  | @insert i s q ih => rw [sum_insert q, sum_insert q]; exact (h i).add ih

theorem Twin.eq_zero (h : Twin x v a c) (z : Null p x v) (l : a = 0) : c = 0 :=
  h.vanish z (l.symm ▸ Regular.zero p)

/-- Periodicity and real arithmetic constraints are independent of the target field. -/
abbrev Tile (R : Type) := ℕ → ℕ → R

def Period {R} (n : ℕ) (f : Tile R) :=
  (∀ i j, f (i + n) j = f i j) ∧ (∀ i j, f i (j + n) = f i j)

def Anti {R} [Add R] [Zero R] (n : ℕ) (f : Tile R) :=
  (∀ i j, f (i + n) j + f i j = 0) ∨ (∀ i j, f i (j + n) + f i j = 0)

def force {R} [Ring R] (f : Tile R) (i j : ℕ) :=
  4 * f (i + 1) (j + 1) - f i (j + 1) - f (i + 2) (j + 1) - f (i + 1) j - f (i + 1) (j + 2)

def stack {R} [AddCommMonoid R] (a u : ℕ) (f : Tile R) (i j : ℕ) :=
  ∑ k ∈ range u, ∑ l ∈ range u, f (i + a * k) (j + a * l)

def Clear (K : Type) [Field K] (n a u : ℕ) :=
  ∀ v : Tile K, Period (2 * n) v → Anti n v → (∀ i j, force v i j = 0) →
    (∀ i j, stack a u v i j = 0) → ∀ i j, v i j = 0

end Fault.Lattice

/- An integral forcing term has an integral solution away from the resonant modes. -/
namespace Fault.Lattice

open Arithmetic Finset

variable {K : Type} [Field K] {p n a u : ℕ}

theorem step_mul {R : Type} {f : ℕ → R} (q : ∀ i, f (i + n) = f i) (i k : ℕ) :
    f (i + n * k) = f i := by
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.mul_succ, ← Nat.add_assoc, q, ih]

theorem step_mod {R : Type} {f : ℕ → R} (q : ∀ i, f (i + n) = f i) (i : ℕ) :
    f (i % n) = f i := by
  have e := step_mul q (i % n) (i / n)
  rw [Nat.mod_add_div] at e
  exact e.symm

theorem Period.reduce {R : Type} {f : Tile R} (q : Period n f) (i j : ℕ) :
    f (i % n) (j % n) = f i j := by
  rw [step_mod (f := fun a => f a (j % n)) (fun k => q.1 k _) i]
  exact step_mod (q.2 i) j

def flat (hn : 0 < n) (i j : ℕ) : Fin n × Fin n :=
  (⟨i % n, Nat.mod_lt _ hn⟩, ⟨j % n, Nat.mod_lt _ hn⟩)

theorem flat_period (hn : 0 < n) {R : Type} (f : Fin n × Fin n → R) :
    Period n (fun i j => f (flat hn i j)) := by
  constructor <;> intro i j <;> simp [flat]

theorem Clear.integral [CharP K p] (hp : p.Prime) (hn : 0 < n) (q : Clear K n a u)
    {f : Tile ℝ} (t : Period (2 * n) f) (r : Anti n f) (g : ∀ i j, Regular p (force f i j))
    (z : ∀ i j, stack a u f i j = 0) (i j : ℕ) : Regular p (f i j) := by
  have hn' : 0 < 2 * n := by omega
  let x : Fin (2 * n) × Fin (2 * n) → ℝ := fun w => f w.1.val w.2.val
  rw [← t.reduce i j]
  change Regular p (x (flat hn' i j))
  apply integral_of_null (K := K) hp
  intro y hy
  let v : Tile K := fun a b => y (flat hn' a b)
  have h (a b) : Twin x y (f a b) (v a b) := by
    have hx : x (flat hn' a b) = f a b := t.reduce a b
    rw [← hx]
    exact Twin.base x y _
  have s : Anti n v := by
    rcases r with r | r
    · exact Or.inl fun a b => ((h _ _).add (h _ _)).eq_zero hy (r a b)
    · exact Or.inr fun a b => ((h _ _).add (h _ _)).eq_zero hy (r a b)
  have l (a b) : force v a b = 0 :=
    (((((h _ _).four.sub (h _ _)).sub (h _ _)).sub (h _ _)).sub (h _ _)).vanish hy (g a b)
  have w (i j) : stack a u v i j = 0 :=
    (Twin.sum _ (fun k => Twin.sum _ fun r => h (i + a * k) (j + a * r))).eq_zero hy (z i j)
  have e := q v (flat_period hn' y) s l w
  intro k
  have eq : flat hn' k.1.val k.2.val = k := by simp [flat, Nat.mod_eq_of_lt]
  rw [← eq]
  exact e _ _

end Fault.Lattice

/- The reflected currents are periodic, with at least one sign reversal at half-period. -/
namespace Fault.Lattice

open Arithmetic Finset

structure Signs (x y : ℝ) : Prop where
  x2 : x * x = 1
  y2 : y * y = 1
  active : x = -1 ∨ y = -1

structure Waves (n : ℕ) (x y : ℝ) (f : Tile ℝ) : Prop where
  shiftX : ∀ i j, f (i + n) j = x * f i j
  shiftY : ∀ i j, f i (j + n) = y * f i j

variable {n u : ℕ} {x y : ℝ} {f g : Tile ℝ}

def repeatTile (n : ℕ) (x y : ℝ) (f : Tile ℝ) : Tile ℝ := fun i j =>
  x^(i / n) * y^(j / n) * f (i % n) (j % n)

theorem repeat_waves (hn : 0 < n) (x y) (f) : Waves n x y (repeatTile n x y f) := by
  constructor <;> intro i j <;> simp [repeatTile, Nat.add_div_right _ hn, pow_succ] <;> ring

theorem repeat_at (x y) (f) {i j} (a : i < n) (b : j < n) :
    repeatTile n x y f i j = f i j := by
  simp [repeatTile, Nat.div_eq_of_lt a, Nat.div_eq_of_lt b, Nat.mod_eq_of_lt a, Nat.mod_eq_of_lt b]

theorem Waves.all (h : Waves n x y f) (i j k l : ℕ) :
    f (i + n * k) (j + n * l) = x^k * y^l * f i j := by
  induction k with
  | zero =>
    simp only [Nat.mul_zero, Nat.add_zero, pow_zero, one_mul]
    induction l with
    | zero => simp
    | succ l ih => rw [Nat.mul_succ, ← Nat.add_assoc, h.shiftY, ih, pow_succ]; ring
  | succ k ih => rw [Nat.mul_succ, ← Nat.add_assoc, h.shiftX, ih, pow_succ]; ring

theorem Waves.reduce (h : Waves n x y f) (i j) :
    f i j = x^(i / n) * y^(j / n) * f (i % n) (j % n) := by
  have e := h.all (i % n) (j % n) (i / n) (j / n)
  rwa [Nat.mod_add_div, Nat.mod_add_div] at e

theorem Waves.period (h : Waves n x y f) (s : Signs x y) : Period (2 * n) f := by
  rw [two_mul]
  constructor
  · intro i j; rw [← Nat.add_assoc, h.shiftX, h.shiftX, ← mul_assoc, s.x2, one_mul]
  · intro i j; rw [← Nat.add_assoc, h.shiftY, h.shiftY, ← mul_assoc, s.y2, one_mul]

theorem Waves.anti (h : Waves n x y f) (s : Signs x y) : Anti n f := by
  rcases s.active with e|e
  · left; intro i j; rw [h.shiftX, e, neg_one_mul, neg_add_cancel]
  · right; intro i j; rw [h.shiftY, e, neg_one_mul, neg_add_cancel]

theorem Waves.scaleDiff (h : Waves n x y f) (q : Waves n x y g) (c : ℝ) :
    Waves n x y (fun i j => f i j - c * g i j) := by
  constructor
  · intro i j; rw [h.shiftX, q.shiftX]; ring
  · intro i j; rw [h.shiftY, q.shiftY]; ring

theorem Waves.stride (h : Waves n x y f) (s : Signs x y) (k : ℕ) :
    Waves (n * (2 * k + 1)) x y f := by
  rw [Nat.mul_add, Nat.mul_one, ← Nat.mul_assoc, Nat.mul_comm n 2]
  constructor
  · intro i j
    rw [← Nat.add_assoc, h.shiftX, step_mul (f := fun a => f a j) (fun a => (h.period s).1 a j)]
  · intro i j
    rw [← Nat.add_assoc, h.shiftY, step_mul ((h.period s).2 i)]

theorem Waves.lap (h : Waves n x y f) : Waves n x y (force f) := by
  constructor
  · intro i j
    simp only [force, Nat.add_right_comm i n 1, Nat.add_right_comm i n 2, h.shiftX]
    ring
  · intro i j
    simp only [force, Nat.add_right_comm j n 1, Nat.add_right_comm j n 2, h.shiftY]
    ring

end Fault.Lattice

/- Elementary orthogonality of characters in a field. -/
namespace Fault.Lattice

open Arithmetic Finset

variable {K : Type} [Field K] {m : ℕ} {x : K}

structure Root (m : ℕ) (x : K) : Prop where
  mp : 0 < m
  nz : (m : K) ≠ 0
  full : x^m = 1
  primitive : ∀ k, 0 < k → k < m → x^k ≠ 1

theorem cyclic_sum {G : Type} [AddCommGroup G] {w : ℕ → G} (h : w m = w 0) :
    (∑ i ∈ range m, w (i + 1)) = ∑ i ∈ range m, w i := by
  have a := sum_range_sub w m
  rw [sum_sub_distrib, h, sub_self] at a
  exact sub_eq_zero.mp a

theorem Root.orthogonal (q : Root m x) {k : ℕ} (a : k < m) :
    (∑ i ∈ range m, (x^i)^k) = if k = 0 then (m : K) else 0 := by
  split
  · subst k; simp
  · rename_i b
    have h : (x^k)^m = 1 := by
      rw [← pow_mul, Nat.mul_comm, pow_mul, q.full, one_pow]
    have w : (∑ i ∈ range m, (x^k)^(i + 1)) = ∑ i ∈ range m, (x^k)^i :=
      cyclic_sum (w := fun i => (x^k)^i) (by simp only [h, pow_zero])
    simp only [pow_succ, ← sum_mul] at w
    have e : ∑ i ∈ range m, (x^k)^i = 0 := by
      apply (mul_eq_zero.mp (show (∑ i ∈ range m, (x^k)^i) * (x^k - 1) = 0 by
        rw [mul_sub, w, mul_one, sub_self])).resolve_right
      exact sub_ne_zero.mpr (q.primitive _ (Nat.pos_of_ne_zero b) a)
    rw [← e]
    exact sum_congr rfl fun i _ => by rw [← pow_mul, ← pow_mul, Nat.mul_comm]

def tune (m : ℕ) (z : K) (f : ℕ → K) := ∑ i ∈ range m, z^i * f i

theorem Root.hear (q : Root m x) (f : ℕ → K) (v : f 0 ≠ 0) :
    ∃ z, z^m = 1 ∧ tune m z f ≠ 0 := by
  have t : ∑ i ∈ range m, tune m (x^i) f = (m : K) * f 0 := by
    unfold tune
    rw [sum_comm]
    calc
      _ = ∑ k ∈ range m, if k = 0 then (m : K) * f k else 0 := by
        refine sum_congr rfl fun k hk => ?_
        rw [← sum_mul, q.orthogonal (mem_range.mp hk)]
        split <;> simp
      _ = _ := by simp [q.mp]
  by_contra g
  have e : ∑ i ∈ range m, tune m (x^i) f = 0 := by
    apply sum_eq_zero
    intro i _
    by_contra h
    exact g ⟨x^i, by rw [← pow_mul, Nat.mul_comm, pow_mul, q.full, one_pow], h⟩
  exact (mul_ne_zero q.nz v) (t.symm.trans e)

theorem power_unit (a : 0 < m) (h : x^m = 1) : x ≠ 0 := by
  intro e
  rw [e, zero_pow a.ne'] at h
  exact zero_ne_one h

theorem tune_next (hm : 0 < m) (h : x^m = 1) (f : ℕ → K) (e : f m = f 0) :
    tune m x (fun i => f (i + 1)) = x⁻¹ * tune m x f := by
  have t := cyclic_sum (w := fun i => x^i * f i) (m := m) (by simp only [h, e, pow_zero])
  simp only [pow_succ', mul_assoc, ← mul_sum] at t
  unfold tune
  rw [← t, inv_mul_cancel_left₀ (power_unit hm h)]

end Fault.Lattice

/- Averaging over translates with step twice the small side. -/
namespace Fault.Lattice

open Arithmetic Finset

variable {n u : ℕ} {x y : ℝ} {f g : Tile ℝ}

theorem stack_force (n u : ℕ) (f : Tile ℝ) (i j) :
    force (stack n u f) i j = stack n u (force f) i j := by
  simp only [stack, force, mul_sum, ← sum_sub_distrib, Nat.add_right_comm i 1,
    Nat.add_right_comm i 2, Nat.add_right_comm j 1, Nat.add_right_comm j 2]

theorem stack_diff (n u : ℕ) (f g : Tile ℝ) (c : ℝ) (i j) :
    stack n u (fun r s => f r s - c * g r s) i j = stack n u f i j - c * stack n u g i j := by
  simp only [stack, mul_sum, sum_sub_distrib]

theorem stack_constant (h : Period n f) (u i j : ℕ) :
    stack n u f i j = (u : ℝ)^2 * f i j := by
  have e (k l) : f (i + n * k) (j + n * l) = f i j := by
    rw [step_mul (f := fun s => f s (j + n * l)) (fun s => h.1 s _), step_mul (h.2 i)]
  simp only [stack, e, sum_const, card_range, nsmul_eq_mul]
  ring

theorem stack_period (h : Period (n * u) f) : Period n (stack n u f) := by
  have step (r : ℕ) : n * (r + 1) = n + n * r := by ring
  constructor
  · intro i j
    have e (l) : f (i + n * u) (j + n * l) = f (i + n * 0) (j + n * l) := by rw [h.1, Nat.mul_zero, Nat.add_zero]
    have w := cyclic_sum (m := u) (w := fun k => ∑ l ∈ range u, f (i + n * k) (j + n * l))
      (by simp only [e])
    simp only [stack, step, Nat.add_assoc] at w ⊢
    exact w
  · intro i j
    apply sum_congr rfl
    intro k _
    have w := cyclic_sum (m := u) (w := fun l => f (i + n * k) (j + n * l))
      (by simp only [h.2, Nat.mul_zero, Nat.add_zero])
    simp only [step, Nat.add_assoc] at w ⊢
    exact w

theorem Waves.stacked (h : Waves n x y f) (a u : ℕ) : Waves n x y (stack a u f) := by
  constructor
  · intro i j; simp only [stack, Nat.add_right_comm i n, h.shiftX, mul_sum]
  · intro i j; simp only [stack, Nat.add_right_comm j n, h.shiftY, mul_sum]

theorem Waves.small {k : ℕ} (h : Waves (n * (2 * k + 1)) x y f) (s : Signs x y) :
    Waves n x y (stack (2 * n) (2 * k + 1) f) := by
  have q := h.stacked (2 * n) (2 * k + 1)
  have p := h.period s
  rw [← Nat.mul_assoc] at p
  have t := stack_period p
  have e (i) : i + n * (2 * k + 1) = i + n + 2 * n * k := by ring
  constructor
  · intro i j
    have r := q.shiftX i j
    rwa [e, step_mul (f := fun l => stack (2 * n) (2 * k + 1) f l j) (fun l => t.1 l _)] at r
  · intro i j
    have r := q.shiftY i j
    rwa [e, step_mul (t.2 i)] at r

end Fault.Lattice
