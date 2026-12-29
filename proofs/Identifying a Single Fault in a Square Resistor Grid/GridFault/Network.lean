import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Variational formulation, change of conductance and the current criterion

A port is an ordered source and sink. `Reads` uses a potential satisfying
Kirchhoff's law. The gain formula and its inverse turn recovery of a
conductance into the positive-ray criterion `diagnosis_iff`.
-/

noncomputable section

/- The finite Dirichlet problem, using the weak form of Kirchhoff's laws.
A pair (u,v) denotes one unit from u to v. No ground needs to be chosen. -/
namespace Fault

variable {V E : Type}
abbrev Potential (V : Type) := V → ℝ
abbrev Port (V : Type) := V × V
abbrev Form (V : Type) := Potential V →ₗ[ℝ] ℝ

def drop (p : Port V) : Form V where
  toFun x := x p.1 - x p.2
  map_add' x y := by simp only [Pi.add_apply]; ring
  map_smul' a x := by simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul]; ring

@[simp] theorem drop_apply (p : Port V) (x : Potential V) :
    drop p x = x p.1 - x p.2 := rfl

section Solve

/- Eliminate one linear constraint at a time. The empty family tests the zero map. -/

private theorem represent (Q : Potential V →ₗ[ℝ] Form V) (S : Finset (Potential V))
    (f : Form V) (h : ∀ y, (∀ u ∈ S, Q u y = 0) → f y = 0) :
    ∃ x, Q x = f := by
  classical
  induction S using Finset.induction_on generalizing f with
  | empty =>
    refine ⟨0, LinearMap.ext fun y => ?_⟩
    rw [h y (by simp), map_zero]
    rfl
  | @insert a s _ ih =>
    by_cases hz : ∀ y, (∀ u ∈ s, Q u y = 0) → Q a y = 0
    · apply ih
      intro y hy
      apply h
      simpa only [Finset.forall_mem_insert] using And.intro (hz y hy) hy
    push_neg at hz
    obtain ⟨v, hv, ha⟩ := hz
    let t := f v / Q a v
    have vanish : ∀ y, (∀ u ∈ s, Q u y = 0) → (f - t • Q a) y = 0 := by
      intro y hy
      have hh := h (y - (Q a y / Q a v) • v) (by
        intro u hu
        rw [map_sub, map_smul, smul_eq_mul]
        rcases Finset.mem_insert.mp hu with rfl | hu
        · rw [div_mul_cancel₀ _ ha, sub_self]
        · rw [hy u hu, hv u hu, mul_zero, sub_self])
      rw [map_sub, map_smul, smul_eq_mul] at hh
      rw [LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
      unfold t
      rw [← hh]
      ring
    obtain ⟨x, hx⟩ := ih _ vanish
    exact ⟨x + t • a, by rw [map_add, map_smul, hx, sub_add_cancel]⟩

def basisAt [DecidableEq V] (v : V) : Potential V :=
  fun u => if u = v then 1 else 0

theorem on_basis [Fintype V] [DecidableEq V] (f : Form V)
    (h : ∀ v, f (basisAt v) = 0) (y : Potential V) : f y = 0 := by
  have split : (∑ v, y v • basisAt v) = y := by
    funext i
    rw [Finset.sum_apply]
    simp [basisAt, Pi.smul_apply]
  calc
    f y = f (∑ v, y v • basisAt v) := congrArg f split.symm
    _ = 0 := by rw [map_sum]; simp [h]

theorem solve [Fintype V] (Q : Potential V →ₗ[ℝ] Form V) (f : Form V)
    (symmetric : ∀ u v, Q u v = Q v u)
    (kernel : ∀ y, Q y y = 0 → f y = 0) :
    ∃ x, Q x = f := by
  classical
  apply represent Q (Finset.univ.image basisAt)
  intro y hy
  apply kernel
  apply on_basis
  intro i
  rw [symmetric]
  exact hy _ (Finset.mem_image_of_mem basisAt (Finset.mem_univ i))

end Solve

variable [Fintype E] (net : E → Port V) (w : E → ℝ)

/-- The bilinear form associated with the weighted graph Laplacian. -/
def energy : Potential V →ₗ[ℝ] Form V where
  toFun x :=
    { toFun := fun y => ∑ i, w i * drop (net i) x * drop (net i) y
      map_add' := by
        intro a b
        simp only [map_add, mul_add, Finset.sum_add_distrib]
      map_smul' := by
        intro r a
        simp only [map_smul, RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intros
        ring }
  map_add' := by
    intro x y
    apply LinearMap.ext
    intro z
    change ∑ i, w i * drop (net i) (x + y) * drop (net i) z =
      (∑ i, w i * drop (net i) x * drop (net i) z) +
      ∑ i, w i * drop (net i) y * drop (net i) z
    simp only [map_add, mul_add, add_mul, Finset.sum_add_distrib]
  map_smul' := by
    intro r x
    apply LinearMap.ext
    intro y
    change ∑ i, w i * drop (net i) (r • x) * drop (net i) y =
      r * ∑ i, w i * drop (net i) x * drop (net i) y
    simp only [map_smul, smul_eq_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intros
    ring

theorem energy_apply (x y : Potential V) :
    energy net w x y = ∑ i, w i * drop (net i) x * drop (net i) y := rfl

theorem energy_symm (x y : Potential V) :
    energy net w x y = energy net w y x := by
  rw [energy_apply, energy_apply]
  apply Finset.sum_congr rfl
  intros
  ring

/-- Kirchhoff's equations. Each vertex test recovers the nodal current balance. -/
def Drives (p : Port V) (x : Potential V) : Prop := energy net w x = drop p

theorem nodal [Fintype V] [DecidableEq V] (p : Port V) (x : Potential V) :
    Drives net w p x ↔ ∀ v, energy net w x (basisAt v) = drop p (basisAt v) := by
  constructor
  · exact fun h _ => LinearMap.congr_fun h _
  · intro h
    apply LinearMap.ext
    intro y
    have hy := on_basis (energy net w x - drop p) (fun v => sub_eq_zero.mpr (h v)) y
    exact sub_eq_zero.mp hy

theorem reciprocity {p q : Port V} {x y : Potential V}
    (hx : Drives net w p x) (hy : Drives net w q y) :
    drop p y = drop q x := by
  unfold Drives at *
  rw [← hx, ← hy, energy_symm]

/-- The physical meter reading. Existence is proved for the networks used below. -/
def Reads (p : Port V) (r : ℝ) : Prop := ∃ x, Drives net w p x ∧ drop p x = r

theorem unique_read {p : Port V} {r s : ℝ}
    (hr : Reads net w p r) (hs : Reads net w p s) : r = s := by
  obtain ⟨x, hx, rfl⟩ := hr
  obtain ⟨y, hy, rfl⟩ := hs
  exact reciprocity net w hy hx

end Fault

/- A single changed edge. The update is derived by substitution into Kirchhoff's
equations. The change can be arbitrarily small and can also be a deletion. -/
namespace Fault

variable {V E : Type} (net : E → Port V)

def Robust : Prop :=
  ∀ e : E, ∀ x : Potential V, (∀ j, j ≠ e → drop (net j) x = 0) →
    ∀ p : Port V, drop p x = 0

def one : E → ℝ := fun _ => 1
def Valid (c : ℝ) : Prop := 0 ≤ c ∧ c ≠ 1
def changed [DecidableEq E] (e : E) (c : ℝ) : E → ℝ :=
  fun j => if j = e then c else 1

variable [Fintype E]

theorem healthy_energy (x : Potential V) :
    energy net one x x = ∑ j, (drop (net j) x)^2 := by
  simp only [energy_apply, one, one_mul, sq]

theorem healthy_exists [Fintype V] [Nonempty E] (hn : Robust net) (p : Port V) :
    ∃ x, Drives net one p x := by
  apply solve _ _ (energy_symm net one)
  intro x hx
  rw [healthy_energy] at hx
  have hu := (Finset.sum_eq_zero_iff_of_nonneg
    (fun j _ => sq_nonneg (drop (net j) x))).mp hx
  exact hn (Classical.arbitrary E) x
    (fun j _ => sq_eq_zero_iff.mp (hu j (Finset.mem_univ j))) p

theorem self_bound (hn : Robust net) (e : E) (z : Potential V)
    (hz : Drives net one (net e) z) :
    0 ≤ drop (net e) z ∧ drop (net e) z < 1 := by
  classical
  have h := healthy_energy net z
  rw [show energy net one z = drop (net e) from hz] at h
  let f := fun j => (drop (net j) z)^2
  have hf : ∀ j ∈ Finset.univ.erase e, 0 ≤ f j := fun j _ => sq_nonneg _
  have he := Finset.add_sum_erase Finset.univ f (Finset.mem_univ e)
  rw [← show drop (net e) z = ∑ i, f i from h] at he
  have le := Finset.sum_nonneg hf
  constructor
  · rw [h]
    exact Finset.sum_nonneg fun i _ => sq_nonneg _
  · by_contra! hb
    have eq : ∑ j ∈ Finset.univ.erase e, f j = 0 := by
      change (drop (net e) z)^2 + _ = _ at he
      nlinarith [mul_nonneg (sub_nonneg.mpr hb) (le_trans zero_le_one hb)]
    have hall := (Finset.sum_eq_zero_iff_of_nonneg hf).mp eq
    have hh := hn e z (fun j hj => sq_eq_zero_iff.mp
      (hall j (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩))) (net e)
    linarith

variable [DecidableEq E]

theorem changed_energy (e : E) (c : ℝ) (x y : Potential V) :
    energy net (changed e c) x y =
      energy net one x y + (c - 1) * drop (net e) x * drop (net e) y := by
  let f := fun j => (if j = e then (c - 1) * drop (net e) x * drop (net e) y else 0)
  have h : ∑ j, f j = (c - 1) * drop (net e) x * drop (net e) y := by simp [f]
  rw [energy_apply, energy_apply, ← h, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  by_cases hj : j = e
  · subst j
    simp only [changed, if_true, one, f]
    ring
  · simp [changed, one, f, hj]

def gain (r c : ℝ) := (1 - c) / (1 + (c - 1) * r)

theorem denom_pos {r c : ℝ} (hr : 0 ≤ r ∧ r < 1) (hc : 0 ≤ c) :
    0 < 1 + (c - 1) * r := by nlinarith [mul_nonneg hc hr.1, hr.2]

theorem gain_ne {r c : ℝ} (hr : 0 ≤ r ∧ r < 1) (hc : Valid c) :
    gain r c ≠ 0 :=
  div_ne_zero (sub_ne_zero.mpr hc.2.symm) (denom_pos hr hc.1).ne'

theorem gain_injective {r c d : ℝ} (hr : 0 ≤ r ∧ r < 1) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (h : gain r c = gain r d) : c = d := by
  have hh := (div_eq_div_iff (denom_pos hr hc).ne' (denom_pos hr hd).ne').mp h
  linarith

theorem response {p : Port V} {x z : Potential V} {e : E} {c : ℝ}
    (hn : Robust net) (hc : 0 ≤ c)
    (hx : Drives net one p x) (hz : Drives net one (net e) z) :
    Reads net (changed e c) p
      (drop p x + gain (drop (net e) z) c * (drop (net e) x)^2) := by
  let u := drop (net e) x
  let r := drop (net e) z
  let a := gain r c * u
  have h0 := (denom_pos (self_bound net hn e z hz) hc).ne'
  have ga : gain r c * (1 + (c - 1) * r) = 1 - c := div_mul_cancel₀ _ h0
  have hs : a + (c - 1) * (u + a * r) = 0 := by
    calc
      _ = u * (gain r c * (1 + (c - 1) * r) - (1 - c)) := by unfold a; ring
      _ = 0 := by rw [ga, sub_self, mul_zero]
  refine ⟨x + a • z, ?_, ?_⟩
  · unfold Drives at *
    apply LinearMap.ext
    intro y
    rw [changed_energy, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
        smul_eq_mul, hx, hz, map_add, map_smul, smul_eq_mul]
    change drop p y + a * drop (net e) y + (c - 1) * (u + a * r) * drop (net e) y = _
    rw [add_assoc, ← add_mul, hs, zero_mul, add_zero]
  · rw [map_add, map_smul, smul_eq_mul, reciprocity net one hx hz]
    unfold a r u
    ring

end Fault

/- Exact identifiability for every possible nonnegative change is equivalent to a
finite test on the undamaged network. There is no lower bound on the severity. -/
namespace Fault

variable {V E I : Type} [Fintype E] [DecidableEq E]
  (net : E → Port V) (tests : I → Port V)

/-- The list of scalar meter readings is physically attainable for one specified fault. -/
def Observes (e : E) (c : ℝ) (m : I → ℝ) : Prop :=
  ∀ i, Reads net (changed e c) (tests i) (m i)

/-- Any two admissible explanations for the same observations agree. -/
def Identifies : Prop :=
  ∀ (e f : E) (c d : ℝ) (m : I → ℝ), Valid c → Valid d →
    Observes net tests e c m → Observes net tests f d m → e = f ∧ c = d

def Separates (J : E → I → ℝ) : Prop :=
  (∀ e, ∃ i, J e i ≠ 0) ∧
  (∀ (e f : E) (k : ℝ), 0 < k → (∀ i, (J e i)^2 = k * (J f i)^2) → e = f)

theorem gain_range {r t : ℝ} (hr : 0 ≤ r ∧ r < 1) (ht : 0 < t) (ht' : t < 1) :
    ∃ c, Valid c ∧ gain r c = t := by
  have h : 0 < 1 + t * r := by nlinarith [mul_nonneg ht.le hr.1]
  let c := 1 - t / (1 + t * r)
  have hc : 0 ≤ c := sub_nonneg.mpr ((div_le_iff₀ h).mpr (by nlinarith [mul_nonneg ht.le hr.1]))
  have hc' : c ≠ 1 := ne_of_lt (sub_lt_self _ (div_pos ht h))
  refine ⟨c, ⟨hc, hc'⟩, ?_⟩
  apply (div_eq_iff (denom_pos hr hc).ne').mpr
  unfold c
  field_simp

theorem read_exists [Fintype V] (hn : Robust net) (e : E) {c : ℝ} (hc : 0 ≤ c) :
    ∃ m, Observes net tests e c m := by
  letI : Nonempty E := ⟨e⟩
  choose x hx using fun i => healthy_exists net hn (tests i)
  obtain ⟨z, hz⟩ := healthy_exists net hn (net e)
  exact ⟨_, fun i => response net hn hc (hx i) hz⟩

theorem diagnosis_iff [Fintype V] (hn : Robust net) (x : I → Potential V)
    (hx : ∀ i, Drives net one (tests i) (x i)) :
    Identifies net tests ↔ Separates (fun e i => drop (net e) (x i)) := by
  constructor
  · intro hid
    constructor
    · intro e
      letI : Nonempty E := ⟨e⟩
      obtain ⟨z, hz⟩ := healthy_exists net hn (net e)
      by_contra! h
      have same (c : ℝ) (hc : 0 ≤ c) :
          Observes net tests e c (fun i => drop (tests i) (x i)) := by
        intro i
        have hi := response net hn hc (hx i) hz
        rw [h i, zero_pow (by decide : 2 ≠ 0), mul_zero, add_zero] at hi
        exact hi
      have hf := hid e e 0 2 _ ⟨le_rfl, by norm_num⟩ ⟨by norm_num, by norm_num⟩
        (same 0 le_rfl) (same 2 (by norm_num))
      norm_num at hf
    · intro e f k hk heq
      letI : Nonempty E := ⟨e⟩
      obtain ⟨u, hu⟩ := healthy_exists net hn (net e)
      obtain ⟨v, hv⟩ := healthy_exists net hn (net f)
      let t := 1 / (2 + k)
      have hp : 0 < 2 + k := by linarith
      have ht : 0 < t := div_pos zero_lt_one hp
      have ht' : t < 1 := (div_lt_iff₀ hp).mpr (by linarith)
      have htk : t * k < 1 := by
        unfold t
        rw [div_mul_eq_mul_div]
        apply (div_lt_iff₀ hp).mpr
        linarith
      obtain ⟨c, hc, he⟩ := gain_range (self_bound net hn e u hu) ht ht'
      obtain ⟨d, hd, hf⟩ := gain_range (self_bound net hn f v hv) (mul_pos ht hk) htk
      apply (hid e f c d
        (fun i => drop (tests i) (x i) + t * (drop (net e) (x i))^2) hc hd ?_ ?_).1
      · intro i
        rw [← he]
        exact response net hn hc.1 (hx i) hu
      · intro i
        dsimp only at heq ⊢
        rw [heq i, ← mul_assoc, ← hf]
        exact response net hn hd.1 (hx i) hv
  · rintro ⟨visible, sep⟩ e f c d m hc hd hs ht
    letI : Nonempty E := ⟨e⟩
    obtain ⟨u, hu⟩ := healthy_exists net hn (net e)
    obtain ⟨v, hv⟩ := healthy_exists net hn (net f)
    let a := gain (drop (net e) u) c
    let b := gain (drop (net f) v) d
    have ha : a ≠ 0 := gain_ne (self_bound net hn e u hu) hc
    have eq (i) : a * (drop (net e) (x i))^2 = b * (drop (net f) (x i))^2 := by
      have h1 := unique_read net _ (response net hn hc.1 (hx i) hu) (hs i)
      have h2 := unique_read net _ (response net hn hd.1 (hx i) hv) (ht i)
      exact add_left_cancel (h1.trans h2.symm)
    have ratio (i) : (drop (net e) (x i))^2 = b / a * (drop (net f) (x i))^2 := by
      rw [div_mul_eq_mul_div, eq_div_iff ha, mul_comm, eq i]
    obtain ⟨i, hi⟩ := visible e
    have pos : 0 < b / a := by
      apply lt_of_not_ge
      intro hnp
      have bad := mul_nonpos_of_nonpos_of_nonneg hnp (sq_nonneg (drop (net f) (x i)))
      rw [← ratio] at bad
      exact not_le_of_gt (sq_pos_of_ne_zero hi) bad
    have ef := sep e f _ pos ratio
    subst f
    have hvu : drop (net e) v = drop (net e) u := reciprocity net one hu hv
    have heq := mul_right_cancel₀ (pow_ne_zero 2 hi) (eq i)
    unfold a b at heq
    rw [hvu] at heq
    exact ⟨rfl, gain_injective (self_bound net hn e u hu) hc.1 hd.1 heq⟩

end Fault
