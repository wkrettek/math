import GridFault.Arithmetic.Residue
import GridFault.Families.Base

/-!
# Checking all three residue tests in one traversal of the 128-square

The two simple poles and the two tests at 257 all use the same exact
integer array. Each quarter of the traversal is checked independently.
-/

noncomputable section
namespace Fault.Lattice.Base.N128
open Grid Deep

abbrev Gap (i j : ℕ) := i = 32 ∨ i = 96 ∨ (i = 1 ∨ i = 127) ∧ (j = 0 ∨ j = 127)

abbrev passes (m : ℤ) (i j : ℕ) (x y z : ℤ) :=
  m ∣ x ∧ m ∣ y ∧ (m ∣ z → Gap i j)

def checkSlot (i j : ℕ) (a b c d : ℤ) :=
  let x := a + b + c + d
  let y := a - b - c + d
  let z := a + b - c - d
  decide (passes 19457 i j x y z ∧ passes 119297 i j x y z ∧ passes (257^2) i j x y z ∧
    (257 : ℤ) ∣ x ∧ (257 : ℤ) ∣ y ∧ ((257 : ℤ) ∣ z → Deep.folded i j ∈ holes ∧ ¬red i j))

def scan (i : ℕ) (a b : List ℤ) :=
  ((List.range 128).zip ((a.zip b).zip (a.reverse.zip b.reverse))).all fun t =>
    checkSlot i t.1 t.2.1.1 t.2.1.2 t.2.2.1 t.2.2.2

theorem scan_read {a b : List ℤ} {i : ℕ} (ha : a.length = 128) (hb : b.length = 128)
    (h : scan i a b = true) (j : Axis 126) :
    checkSlot i j.val (a.getD j.val 0) (b.getD j.val 0)
      (a.getD j.rev.val 0) (b.getD j.rev.val 0) = true := by
  let ts := (List.range 128).zip ((a.zip b).zip (a.reverse.zip b.reverse))
  have hj : j.val < 128 := j.isLt
  have hr : j.rev.val < 128 := j.rev.isLt
  have ht : j.val < ts.length := by simp [ts, ha, hb, hj]
  have e := List.all_eq_true.mp h _ (List.getElem_mem ht)
  simp only [ts, List.getElem_zip, List.getElem_range, List.getElem_reverse] at e
  simp only [List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (show j.val < a.length by omega),
    List.getElem?_eq_getElem (show j.val < b.length by omega),
    List.getElem?_eq_getElem (show j.rev.val < a.length by omega),
    List.getElem?_eq_getElem (show j.rev.val < b.length by omega), Option.getD_some]
  have ra : a.length - 1 - j.val = j.rev.val := by rw [Fin.val_rev]; omega
  have rb : b.length - 1 - j.val = j.rev.val := by rw [Fin.val_rev]; omega
  simpa only [ra, rb] using e

def scan128 (d : ℤ) (z : List ℤ) :=
  (List.ofFn (id : Row 126 → Row 126)).all fun i =>
    scan (i.val + 1) (pair d z i.val).2 (pair d z i.rev.val).2

def block (c : ℕ) (d : ℤ) (z : List ℤ) :=
  (List.ofFn (id : Row 126 → Row 126)).all fun i =>
    if i.val / 32 = c then scan (i.val + 1) (pair d z i.val).2 (pair d z i.rev.val).2 else true

theorem combine {d : ℤ} {z : List ℤ}
    (a : block 0 d z = true) (b : block 1 d z = true)
    (c : block 2 d z = true) (e : block 3 d z = true) : scan128 d z = true := by
  simp only [block, scan128, List.all_eq_true, List.mem_ofFn, id_eq, ite_eq_right_iff] at *
  intro i hi
  have h : i.val / 32 = 0 ∨ i.val / 32 = 1 ∨ i.val / 32 = 2 ∨ i.val / 32 = 3 := by omega
  exact h.elim (a _ hi) fun l => l.elim (b _ hi) fun k => k.elim (c _ hi) (e _ hi)

set_option maxRecDepth 150000
set_option maxHeartbeats 200000000

theorem piece0 : block 0 denom start = true := by decide +kernel

theorem piece1 : block 1 denom start = true := by decide +kernel

theorem piece2 : block 2 denom start = true := by decide +kernel

theorem piece3 : block 3 denom start = true := by decide +kernel

theorem audited : scan128 denom start = true := combine piece0 piece1 piece2 piece3

abbrev Pass (m : ℤ) (a : Data 126) (i : Row 126) (j : Axis 126) :=
  passes m (i.val + 1) j.val (H a i j) (V a i j) (T a i j)

theorem residues (i : Row 126) (j : Axis 126) :
    Pass 19457 array128 i j ∧ Pass 119297 array128 i j ∧ Pass (257^2) array128 i j ∧
    (257 : ℤ) ∣ H array128 i j ∧ (257 : ℤ) ∣ V array128 i j ∧
    ((257 : ℤ) ∣ T array128 i j → Deep.folded (i.val + 1) j.val ∈ holes ∧ ¬red (i.val + 1) j.val) := by
  have h := audited
  simp only [scan128, List.all_eq_true, List.mem_ofFn, id_eq] at h
  have v := scan_read ((pair_len _).trans correct_length) ((pair_len _).trans correct_length)
    (h i ⟨i, rfl⟩) j
  rw [pair_eq (r := 126) correct_length, pair_eq (r := 126) correct_length] at v
  exact of_decide_eq_true v

theorem exact_mask : mask (realize denom array128) := by
  apply test_mask (w := denom / 257) exact_grid (by decide +kernel) (by decide +kernel)
  simp only [test128, List.all_eq_true, List.mem_ofFn, id_eq, decide_eq_true_eq]
  exact fun i _ j _ => (residues i j).2.2.2

end Fault.Lattice.Base.N128
