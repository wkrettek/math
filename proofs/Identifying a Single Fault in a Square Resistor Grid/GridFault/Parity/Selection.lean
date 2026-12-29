import GridFault.Parity.Classification
import GridFault.Parity.Signals

/-!
# Lifting parity restrictions to the physical grid
-/

noncomputable section

/- A uniform restriction on both positions in any collision on an even grid. -/
namespace Fault.Grid
open Region Arithmetic
variable {m d : ℕ} {f : Field m (m + 1)} {s u : Site m} {t : ℝ}

def shortCut (s : Site m) := min (s.i.val + 1) (s.i.rev.val + 1)

def originRatio (g : Field m (m + 1)) :=
  wired g 1 1 1 0 / wired g 1 (-1) 1 0

theorem plain_flip {c x y : ℝ} (h : Plain c x y) : Plain c x (-y) := by
  rcases h with ⟨a, b⟩|⟨e, l, w, u, z⟩
  · exact .inl ⟨a, by simpa using b.neg⟩
  obtain ⟨k, hk, h⟩ := z
  exact .inr ⟨e, l, by rwa [abs_neg], u, -k - 1, hk.neg.sub (Regular.one _), by norm_num at *; linarith⟩

end Fault.Grid

/- On a side divisible by 32, a quarter-grid obstruction can only lie on four residue classes. -/
namespace Fault.Arithmetic.Q2.Cut
open Polynomial Finset
variable {m : ℕ} {L : Op m} {x : Cen L}

def selected (m i j : ℕ) := i % 4 = 2 ∧ i + 2 ≤ j ∧
  ((m - j) % 32 = 0 ∨ (m - j) % 32 = 1 ∨ (m - j) % 32 = 10 ∨ (m - j) % 32 = 23)

def values (l : ℕ) := gR l 0 % 32 = 0 →
  ((l + 1) % 32 = 0 ∨ (l + 1) % 32 = 1 ∨ (l + 1) % 32 = 10 ∨ (l + 1) % 32 = 23)

instance (l : ℕ) : Decidable (values l) := by unfold values; infer_instance

set_option maxHeartbeats 3000000 in
theorem rows_check : ((List.range 32).all fun l => decide (values l)) = true := by decide +kernel

theorem rows_value (l : ℕ) : values l := by
  have a : values (l % 32) := of_decide_eq_true (List.all_eq_true.mp rows_check (l % 32)
    (List.mem_range.mpr (Nat.mod_lt _ (by decide))))
  unfold values gR gRaw at *
  simpa only [Nat.mod_add_mod] using a

variable {i j k l : ℕ} {H V T : ℝ}

theorem detect (hm : 16 ∣ m) (hp : 16 ≤ m) (hi : 1 ≤ i) (ik : i = 2 * k)
    (u : i % 4 = 2) (b : i + 2 ≤ j) (a : m - j = l + 1)
    {h v g : ℕ → ℝ}
    (rh : Rows k 6 h (hR l)) (rv : Rows k 5 v (vR l)) (rg : Rows k 5 g (gR l))
    (eh : weighted k h = -4 * (H / i)) (ev : weighted k v = V / (m * i : ℝ))
    (eg : weighted k g = 4 * m * T / i) : Safe (H / T) (V / T) ∨ selected m i j := by
  obtain ⟨_, _, d, e, p, q, r, _⟩ := row_data l
  have ku : k % 2 = 1 := by omega
  have ch := rh.odd (by decide) ku (Int.dvd_of_emod_eq_zero d) (Int.dvd_of_emod_eq_zero e)
  have cv := rv.odd (by decide) ku (Int.dvd_of_emod_eq_zero p) (dvd_mul_right _ _)
  have cg := rg.odd (by decide) ku (Int.dvd_of_emod_eq_zero q) (dvd_mul_right _ _)
  rw [eh] at ch
  rw [ev] at cv
  rw [eg] at cg
  by_cases f : Modulo 2 5 (4 * m * T / i) 0
  · right
    have w : gR l 0 % 32 = 0 := Int.emod_eq_zero_of_dvd (by simpa using cg.unique f)
    refine ⟨u, b, ?_⟩
    rw [a]
    exact rows_value l w
  have t : Regular 2 (16 / (4 * m * T / i)) := by
    simpa [show (2 : ℝ)^4 = 16 by norm_num] using cg.regular.inv_bound (k := 4) f
  exact .inl (lowerSafe hm hp hi
    (row_Hreg ((ch.weaken (by decide : 2 ≤ 6)).changeInt (by norm_num; omega)))
    cv.regular t)

theorem below {H V T : Columns} {f : Frame m} (q : Tr f)
    (hm : 16 ∣ m) (hp : 16 ≤ m) (w : Quarter m H V T)
    (hk : 1 ≤ k) (j : Fin m) (e : 2 * k + 2 ≤ j.val) (a : (2 * k) % 4 = 2) :
    Safe (H (2 * k) j.val / T (2 * k) j.val) (V (2 * k) j.val / T (2 * k) j.val) ∨
      selected m (2 * k) j.val := by
  have b : 13 ≤ m := by omega
  let l := m - j.val - 1
  have el : m - j.val = l + 1 := by unfold l; omega
  exact detect hm hp (by omega) rfl a e el
    (q.rowH hm b (k := k) (l := l) (by omega)) (q.rowV hm b j e el) (q.rowG hm b j e el)
    (q.lowerH hm b w.h hk j e el) (q.lowerV hm b w.v hk j e) (q.lowerG hm b w.t hk j e)

end Fault.Arithmetic.Q2.Cut

/- A collision on a multiple of 32 must involve an exceptional row, with both rows exceptional for
opposite orientations. -/
namespace Fault.Arithmetic.Q2.Cut
open Polynomial Finset
variable {m : ℕ} {L : Op m} {x : Cen L}

variable {H V T : Columns} {i : ℕ}

theorem selection (hm : 16 ∣ m) (hp : 16 ≤ m) (q : Quarter m H V T)
    (h : 1 ≤ i) (hi : i ≤ m) (j : Fin m) :
    Plain (H 1 0 / T 1 0) (H i j.val / T i j.val) (V i j.val / T i j.val) ∨
    selected m i j.val ∧ Thin (2 * m) (H i j.val / T i j.val) (V i j.val / T i j.val) := by
  rcases classified _ _ _ _ hm hp q i h hi _ j.isLt with a|⟨a, b⟩
  · exact .inl a.1
  obtain ⟨f⟩ := Frame.exists_frame (m := m) (by omega) (by omega)
  obtain ⟨r⟩ := f.transfer (by omega)
  have p : 13 ≤ m := by omega
  by_cases w : j.val ≤ i + 1
  · have e : Easy m i j.val (H i j.val) (V i j.val) := r.easy hm p q.h q.v h hi j
    have t := propagate q.t hm hp (fun j hj => initial r hm p q.t ⟨j, hj⟩) i hi _ j.isLt
    have z := value_key h j.isLt (by omega) (.inl w)
    have v (x : ℝ) (hx : Regular 2 (4 * x)) (u : ¬diag i j.val → Regular 2 x) :
        Modulo 2 4 (x / T i j.val) 0 := by
      apply regularUpper hm hp
      by_cases d : diag i j.val
      · have y := z.2 (by unfold diag at d; omega)
        have k := t.regular.inv_bound (k := 2) (fun g =>
          (t.weaken (by decide : 3 ≤ 6)).impossible g (by norm_num; omega))
        convert hx.mul k using 1; ring
      have y := z.1
      have k := t.regular.inv_bound (k := 4) (fun g =>
        (t.weaken (by decide : 5 ≤ 6)).impossible g (by norm_num; omega))
      convert (u d).mul k using 1; ring
    exact .inl (.inl ⟨(v _ e.h (fun d => (e.off d).1)).weaken (by decide),
      (v _ e.v (fun d => (e.off d).2)).weaken (by decide)⟩)
  obtain ⟨k, rfl⟩ : 2 ∣ i := by omega
  rcases below (k := k) r hm hp q (by omega) j (by omega) b with v|v
  · exact .inl (.inl v)
  exact .inr ⟨v, a⟩

end Fault.Arithmetic.Q2.Cut

/- The four residue classes of the reflected row are necessary on both sides of a mixed collision. -/
namespace Fault.Grid
open Region Arithmetic Q2.Cut
variable {m d : ℕ} {f : Field m (m + 1)} {s u : Site m} {t : ℝ}

def markedRow (d : ℕ) (s : Site m) := selected d (shortCut s) s.j.val

theorem row_alternatives (g : Green f) (h : m + 2 = 2 * d) (a : 16 ∣ d) (s : Site m) :
    Plain (originRatio f) (radial f s) (axial f s) ∨
    markedRow d s ∧ Thin (2 * d) (radial f s) (axial f s) := by
  have p : 16 ≤ d := by omega
  have z := g.quarter h (by omega)
  have e := s.upper
  rw [Fin.lt_def, Fin.val_rev] at e
  have j : s.j.val < d := by omega
  have v : shortCut s ≤ d := by unfold shortCut; rw [Fin.val_rev]; omega
  have k : 1 ≤ shortCut s := by unfold shortCut; omega
  have x := selection a p z k v ⟨_, j⟩
  rcases min_choice (s.i.val + 1) (s.i.rev.val + 1) with r|r
  · change shortCut s = s.i.val + 1 at r
    unfold markedRow
    rw [r] at x
    rw [r, ← (wired_coordinates f s).1, ← (wired_coordinates f s).2]
    exact x
  change shortCut s = s.i.rev.val + 1 at r
  let u : Site m := ⟨s.i.rev, s.j, s.upper⟩
  have er : radial f u = radial f s := by
    simp only [radial, X, Y, Z, u, bottom_rev, Fin.rev_rev]
    ring
  have ea : axial f u = -axial f s := by
    simp only [axial, X, Y, u, Fin.rev_rev]
    ring
  unfold markedRow
  rw [r] at x
  rw [r, ← er, show axial f s = -axial f u by rw [ea, neg_neg],
      ← (wired_coordinates f u).1, ← (wired_coordinates f u).2]
  rcases x with x|⟨k, c, b, y, hv, a'⟩
  · exact .inl (plain_flip x)
  exact .inr ⟨k, -c, -b, y.neg, by omega, by simp only [u, a', mul_neg]⟩

def restricted (d : ℕ) (r : Region) (s u : Site m) :=
    (r = north ∧ (markedRow d s ∨ markedRow d u)) ∨
    ((r = west ∨ r = east) ∧ markedRow d s ∧ markedRow d u)

theorem restricted_pair (h : m + 2 = 2 * d) (a : 16 ∣ d) {r : Region} (hr : r ≠ south)
    (ht : 0 < t) (e : Match3 (locate south s) (locate r u) t) : restricted d r s u := by
  obtain ⟨f, g⟩ := green_exists m
  have x := row_alternatives g h a s
  have y := row_alternatives g h a u
  have b : Modulo 2 1 (2 * (d : ℝ)) 0 := by
    simpa only [Nat.cast_ofNat, pow_one] using Modulo.ofRegular (Regular.nat 2 d) 1
  by_cases q : r = north
  · left
    refine ⟨q, ?_⟩
    subst r
    rcases x with x|x
    · rcases y with y|y
      · exact (plain_along x y (g.along ht e).1 (g.along ht e).2).elim
      exact .inr y.1
    exact .inl x.1
  have v : r = west ∨ r = east := by cases r <;> simp_all
  have z := g.across v e
  right
  refine ⟨v, ?_⟩
  rcases x with x|x <;> rcases y with y|y
  · exact (plain_across x y z).elim
  · exact (thin_vertical b x y.2 z).elim
  · exact (thin_horizontal b x.2 y z).elim
  exact ⟨x.1, y.1⟩

end Fault.Grid
