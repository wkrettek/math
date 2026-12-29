import GridFault.Network
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum

/-!
# The prescribed experiment on an n by n square

The question is `Claim m` for every natural number `m`. The first two tests
are fixed side drives. Only the last source depends on the parity of the
side length. See `criterion` for the equivalent healthy-current problem.
-/

noncomputable section

/- The side length is indexed as m + 2 so that every square grid here has
at least two vertices per side. First coordinate across, second down. -/
namespace Fault.Grid

abbrev Axis (m : ℕ) := Fin (m + 2)
abbrev Node (m : ℕ) := Axis m × Axis m
abbrev Slot (m : ℕ) := Fin (m + 1) × Axis m
abbrev Edge (m : ℕ) := Slot m ⊕ Slot m

/-- An index pair (i, j) denotes physical cut i + 1 at row j, transposed on vertical edges. -/
def link (m : ℕ) : Edge m → Port (Node m)
  | .inl (i, j) => ((i.castSucc, j), (i.succ, j))
  | .inr (i, j) => ((j, i.castSucc), (j, i.succ))

def A (m : ℕ) : Node m := (0, 0)
def B (m : ℕ) : Node m := (Fin.last (m + 1), 0)
def C (m : ℕ) : Node m := (0, Fin.last (m + 1))
def D (m : ℕ) : Node m := (Fin.last (m + 1), Fin.last (m + 1))
def E (m : ℕ) : Node m := (1, 0)

def triple {α : Type} (a b c : α) (i : Fin 3) : α :=
  if i = 0 then a else if i = 1 then b else c

/-- Top, left, then BD on even grids or ED on odd grids. -/
def tests (m : ℕ) : Fin 3 → Port (Node m) :=
  triple (A m, B m) (A m, C m) (if (m + 2) % 2 = 0 then B m else E m, D m)

private lemma chain {n : ℕ} (f : Fin (n + 1) → ℝ)
    (h : ∀ i : Fin n, f i.castSucc = f i.succ) (a b) : f a = f b := by
  have all : ∀ i, f 0 = f i :=
    Fin.induction rfl (fun i ih => ih.trans (h i))
  exact (all a).symm.trans (all b)

/-- One missing edge always leaves the remaining lattice connected. -/
theorem robust (m : ℕ) : Robust (link m) := by
  rintro (⟨a, b⟩ | ⟨a, b⟩) x hx ⟨⟨u, v⟩, ⟨r, s⟩⟩
  · obtain ⟨j, hj⟩ := exists_ne b
    have vert (i : Axis m) := chain (n := m + 1) (fun t => x (i, t))
      (fun k => sub_eq_zero.mp (hx (.inr (k, i)) (by simp)))
    have hor := chain (n := m + 1) (fun t => x (t, j))
      (fun k => sub_eq_zero.mp (hx (.inl (k, j)) (by simp [hj])))
    exact sub_eq_zero.mpr ((vert u v j).trans ((hor u r).trans (vert r j s)))
  · obtain ⟨j, hj⟩ := exists_ne b
    have hor (i : Axis m) := chain (n := m + 1) (fun t => x (t, i))
      (fun k => sub_eq_zero.mp (hx (.inl (k, i)) (by simp)))
    have vert := chain (n := m + 1) (fun t => x (j, t))
      (fun k => sub_eq_zero.mp (hx (.inr (k, j)) (by simp [hj])))
    exact sub_eq_zero.mpr ((hor v u j).trans ((vert v s).trans (hor s j r)))

/-- Two admissible explanations of the same record agree on the edge and its conductance. -/
def Claim (m : ℕ) := Identifies (link m) (tests m)

theorem every_fault_measurable (m) (e : Edge m) {c} (hc : 0 ≤ c) :
    ∃ y, Observes (link m) (tests m) e c y :=
  read_exists _ _ (robust m) e hc

def healthy (m) (i : Fin 3) : Potential (Node m) :=
  Classical.choose (healthy_exists _ (robust m) (tests m i))

theorem healthy_spec (m) (i : Fin 3) :
    Drives (link m) one (tests m i) (healthy m i) :=
  Classical.choose_spec (healthy_exists _ (robust m) (tests m i))

def current (m) (e : Edge m) (i : Fin 3) : ℝ := drop (link m e) (healthy m i)

theorem criterion (m : ℕ) : Claim m ↔ Separates (current m) :=
  diagnosis_iff _ _ (robust m) _ (healthy_spec m)

/- Local form of the healthy grid equation, with endpoint reflection. -/

variable {r m : ℕ}

def prev : Fin (r + 1) → Fin (r + 1) := Fin.cases 0 Fin.castSucc
def next (i : Fin (r + 1)) : Fin (r + 1) :=
  if h : i.val < r then ⟨i.val + 1, Nat.succ_lt_succ h⟩ else i

@[simp] theorem prev_zero : prev (0 : Fin (r + 1)) = 0 := rfl
@[simp] theorem prev_succ (i : Fin r) : prev i.succ = i.castSucc := by simp [prev]
@[simp] theorem next_last : next (Fin.last r) = Fin.last r := by simp [next]
@[simp] theorem next_cast (i : Fin r) : next i.castSucc = i.succ := by simp [next, i.isLt]; rfl

def lap {R : Type} [Sub R] [Add R] (x : Node m → R) (v : Node m) : R :=
  x v - x (prev v.1, v.2) + (x v - x (next v.1, v.2)) +
  (x v - x (v.1, prev v.2) + (x v - x (v.1, next v.2)))

def supply {R : Type} [Zero R] [Sub R] (p : Port (Node m)) (v : Node m) (d : R) : R :=
  (if p.1 = v then d else 0) - (if p.2 = v then d else 0)

private theorem path_sum (f g : Fin (r + 1) → ℝ) :
    (∑ i, (f i - f (prev i) + (f i - f (next i))) * g i) =
    ∑ i : Fin r, (f i.castSucc - f i.succ) * (g i.castSucc - g i.succ) := by
  simp only [add_mul, Finset.sum_add_distrib]
  rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc (fun i => (f i - f (next i)) * g i)]
  simp only [prev_zero, sub_self, zero_mul, zero_add, prev_succ, next_cast, next_last, add_zero]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intros
  ring

theorem parts (x y : Potential (Node m)) :
    energy (link m) one x y = ∑ v, lap x v * y v := by
  rw [energy_apply, Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_prod_type,
    Fintype.sum_prod_type]
  simp only [link, one, drop_apply, one_mul]
  conv_rhs =>
    unfold lap
    simp only [add_mul _ (_ + _), Finset.sum_add_distrib]
  congr 1
  · rw [Finset.sum_comm, Finset.sum_comm (f := fun i j =>
      (x (i, j) - x (prev i, j) + (x (i, j) - x (next i, j))) * y (i, j))]
    exact Finset.sum_congr rfl fun j _ =>
      (path_sum (fun i => x (i, j)) (fun i => y (i, j))).symm
  · rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ =>
      (path_sum (fun i => x (j, i)) (fun i => y (j, i))).symm

theorem balance (p : Port (Node m)) (x : Potential (Node m)) :
    Drives (link m) one p x ↔ ∀ v, lap x v = supply p v (1 : ℝ) := by
  rw [nodal]
  apply forall_congr'
  intro v
  rw [parts, drop_apply]
  simp [supply, basisAt]

end Fault.Grid
