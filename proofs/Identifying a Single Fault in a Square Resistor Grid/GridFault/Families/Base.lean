import GridFault.Arithmetic.Tile
import GridFault.Column

/-!
# The exact column and boundary check at side 128
-/

noncomputable section

/- A streaming verification of the exact column recurrence keeps memory bounded. -/
namespace Fault.Lattice.Deep
open Arithmetic

open Grid Base

def advance (left : ℤ) (a : List ℤ) : List ℤ → List ℤ
| [] => []
| x::xs => (4 * x - a.headD 0 - left - xs.headD x)::advance x a.tail xs

def bump (a b : List ℤ) := advance (b.headD 0) a b

@[simp] theorem len_advance (b a : List ℤ) (c : ℤ) :
    (advance c a b).length = b.length := by
  induction b generalizing a c <;> simp_all [advance]

theorem read_advance (b a : List ℤ) (c : ℤ) (j : ℕ) (h : j < b.length) :
    (advance c a b).getD j 0 = 4 * b.getD j 0 - a.getD j 0 - (c::b).getD j 0 -
       b.getD (j + 1) (b.getD j 0) := by
  induction b generalizing a c j with
  | nil => simp at h
  | cons x xs ih =>
    cases j with
    | zero => cases xs <;> cases a <;> rfl
    | succ j =>
      have e := ih a.tail x j (by simpa using h)
      cases a <;> simpa [advance, List.getD_eq_getElem?_getD, Nat.succ_eq_add_one] using e

theorem read_bump {r : ℕ} (b a : List ℤ) (l : b.length = r + 1) (j : Fin (r + 1)) :
    (bump a b).getD j.val 0 = 4 * b.getD j.val 0 - a.getD j.val 0 -
      b.getD (prev j).val 0 - b.getD (next j).val 0 := by
  rw [bump, read_advance _ _ _ _ (by omega)]
  have e : (b.headD 0::b).getD j.val 0 = b.getD (prev j).val 0 := by
    induction j using Fin.cases with
    | zero => cases b <;> rfl
    | succ j => rw [prev_succ]; rfl
  rw [e]
  congr 1
  unfold next
  split
  · simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : j.val + 1 < b.length)]
    rfl
  · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega : b.length ≤ j.val + 1)]

def pair (d : ℤ) (z : List ℤ) : ℕ → List ℤ × List ℤ
| 0 => ([d], z)
| k + 1 =>
    let (a, b) := pair d z k
    (b, bump a b)

variable {r : ℕ} {d : ℤ} {z : List ℤ}

theorem pair_len (k : ℕ) : (pair d z k).2.length = z.length := by
  induction k with
  | zero => rfl
  | succ k ih => simp [pair, bump, ih]

theorem pair_eq (l : z.length = r + 2) (k : ℕ) : pair d z k = cols r d z k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [cols, ← ih, pair]
    refine Prod.ext rfl ?_
    change bump _ _ = _
    apply List.ext_getElem
    · simp [bump, pair_len, l]
    intro i h h'
    have hi : i < r + 2 := by simpa [bump, pair_len, l] using h
    rw [List.getElem_ofFn]
    have g := read_bump _ (pair d z k).1 ((pair_len (d := d) k).trans l) ⟨i, hi⟩
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h] at g
    exact g

end Fault.Lattice.Deep

/- The single vanishing end column certifies every node equation, including the reflected boundary. -/
namespace Fault.Lattice.Deep
open Arithmetic

open Grid Base
variable {r : ℕ} {d : ℤ} {z : List ℤ}

theorem last_zero {b : List ℤ} (h : b.all (fun t => t == 0) = true) (j : ℕ) :
    b.getD j 0 = 0 := by
  rw [List.getD_eq_getElem?_getD]
  by_cases q : j < b.length
  · rw [List.getElem?_eq_getElem q]
    exact eq_of_beq ((List.all_eq_true.mp h) _ (List.getElem_mem q))
  simp [List.getElem?_eq_none (by omega : b.length ≤ j)]

theorem endpoint (l : z.length = r + 2) (hd : 0 < d)
    (h : (pair d z (r + 1)).2.all (fun t => t == 0) = true) :
    grid d (entry r d z) = true := by
  simp only [grid, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_ofFn, id_eq]
  refine ⟨hd, ?_⟩
  intro i _ j _
  let A := entry r d z
  have cur (i : Row r) (j : Axis r) :
      A i j = (pair d z i.val).2.getD j.val 0 := by rw [pair_eq l]; rfl
  have e : (pair d z (i.val + 1)).2.getD j.val 0 =
      4 * A i j - (pair d z i.val).1.getD j.val 0 - A i (prev j) - A i (next j) := by
    rw [pair]
    exact read_bump _ _ ((pair_len _).trans l) j
      |>.trans (by rw [cur, cur, cur])
  have step : (pair d z (i.val + 1)).2.getD j.val 0 =
      if i = Fin.last r then 0 else A (next i) j := by
    split
    · subst i
      exact last_zero h _
    · rename_i v
      have hi : i.val < r := by by_contra z; apply v; rw [Fin.ext_iff, Fin.val_last]; omega
      rw [cur]
      simp [next, hi]
  have old : (pair d z i.val).1.getD j.val 0 =
      (if i = 0 then 0 else A (prev i) j) + (if 0 = i ∧ 0 = j then d else 0) := by
    induction i using Fin.cases with
    | zero =>
      simp only [Fin.val_zero, pair, if_true, zero_add, true_and]
      induction j using Fin.cases with
      | zero => rfl
      | succ j => simp [List.getD_eq_getElem?_getD, Ne.symm (Fin.succ_ne_zero j)]
    | succ i => simp [pair, cur, Ne.symm (Fin.succ_ne_zero i)]
  rw [step, old] at e
  change 4 * A i j - (if i = 0 then 0 else A (prev i) j) -
    (if i = Fin.last r then 0 else A (next i) j) - A i (prev j) - A i (next j) = _
  rw [e]; ring

end Fault.Lattice.Deep

/- All 127 × 128 stencils are checked by reduction. -/
namespace Fault.Lattice.Base.N128
open Deep

set_option maxRecDepth 150000
set_option maxHeartbeats 200000000

propose_column 128 denom start

def array128 : Data 126 := entry 126 denom start

theorem correct_length : start.length = 128 := by decide +kernel

theorem positive : 0 < denom := by decide +kernel

theorem last_col : ((pair denom start 127).2.all (fun z => z == 0)) = true := by decide +kernel

theorem exact_grid : grid denom array128 = true :=
  endpoint (r := 126) correct_length positive last_col

end Fault.Lattice.Base.N128
