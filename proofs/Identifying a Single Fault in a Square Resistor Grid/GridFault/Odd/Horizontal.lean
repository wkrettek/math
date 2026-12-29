import GridFault.Odd.Wedge
import GridFault.Odd.Windows

/-!
# Horizontal pairs in opposite halves
-/

noncomputable section

/- Near the shifted source the fifth wire already has a two percent current. -/
namespace Fault.Grid.Panel
open Rim

variable {m n k : ℕ}

variable {g : Field m (m + 1)}

theorem first_floor (hg : Green g) (hm : 150 ≤ m + 2) (s : Site m)
    (x : s.i.val = 0) (y : s.j.val ≤ 5) :
    1 / 50 < top g s.i s.j := by
  obtain ⟨d, h, w⟩ := witness5
  have p := ((ratio_le w).trans ((lower h (by omega) hg).side_lo hg (by omega)
    (by decide : 0 ≤ 47) (by decide : 5 + 38 + 5 ≤ 47 + 1)))
  have a : s.i = 0 := Fin.ext x
  have b : s.j ≤ ix (m + 1) 5 := by rw [Fin.le_def, ix_val (by omega)]; exact y
  have r : g 0 (ix (m + 1) 5) ≤ g 0 s.j := by
    rcases b.eq_or_lt with u|u
    · rw [u]
    exact (hg.decreases 0 u).le
  rw [top, a]
  norm_num [sample, side, rate, ix_zero] at p
  have e := hg.pos 0 (ix (m + 1) 5).rev
  have z := hg.pos (Fin.rev 0) s.j
  linarith only [e, r, p, z]

end Fault.Grid.Panel

/- Transport a small signed comparison table to the corner of an arbitrarily large rectangle. -/
namespace Fault.Grid.Panel
open Rim

variable {m n k : ℕ}

abbrev Data := List (List ℤ)
abbrev unit : ℤ := 1000000000000
abbrev tick : ℤ := 1000000000

def cell (n : ℕ) (v : Data) (i j : ℕ) : ℤ :=
  if i < n ∧ j < n then (v.getD i []).getD j 0 else 0

def step (n : ℕ) (v : Data) (i j : ℕ) :=
  4 * cell n v i j - (if i = 0 then 0 else cell n v (i - 1) j) - cell n v (i + 1) j -
    cell n v i (j - 1) - cell n v i (j + 1)

def source (c b : ℤ) (i j : ℕ) :=
  (if i = 0 ∧ j = 0 then (c + 2 * b) * tick else 0) - (if i = 1 ∧ j = 0 then b * tick else 0)

def check (n : ℕ) (c b : ℤ) (v : Data) : Bool :=
  1 ≤ n && (List.range (n + 1)).all fun i => (List.range (n + 1)).all fun j =>
    decide (step n v i j ≤ source c b i j)

variable {v : Data} {c b : ℤ}

theorem zero (v : Data) (i j : ℕ) (a : n ≤ i ∨ n ≤ j) : cell n v i j = 0 := by
  rw [cell, if_neg (by omega)]

theorem global (h : check n c b v = true) (i j : ℕ) : step n v i j ≤ source c b i j := by
  simp only [check, List.all_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq] at h
  by_cases p : i < n + 1 ∧ j < n + 1
  · exact h.2 i p.1 j p.2
  have a := h.1
  rw [step, zero _ i j (by omega), zero _ (i - 1) _ (by omega), zero _ (i + 1) _ (by omega),
    zero _ i (j - 1) (by omega), zero _ i (j + 1) (by omega), source, if_neg (show ¬(i = 0 ∧ j = 0) by omega),
    if_neg (show ¬(i = 1 ∧ j = 0) by omega)]
  simp

noncomputable def plate (n : ℕ) (v : Data) (m : ℕ) : Field m (m + 1) :=
  fun i j => (cell n v i.val j.val : ℝ) / unit

theorem dix (g : Row m → ℝ) (i : Row m) :
    line true g i = 2 * g i - (if i = 0 then 0 else g (prev i)) -
      (if i = Fin.last m then 0 else g (next i)) := by
  simp only [line, true_and]
  split_ifs with a b b
  · rw [show prev i = i by rw [a, prev_zero], show next i = i by rw [b, next_last]]
    ring
  · rw [show prev i = i by rw [a, prev_zero]]
    ring
  · rw [show next i = i by rw [b, next_last]]
    ring
  ring

end Fault.Grid.Panel

/- The left edge is killed and the top edge is reflected. The zero extension includes the full
one-step boundary. -/
namespace Fault.Grid.Panel
open Rim

variable {m n k : ℕ}

noncomputable section
variable {v : Data} {c b : ℤ} {g : Field m (m + 1)}

theorem next_cell (h : n ≤ m) (i : Row m) (j : Axis m) :
    (if i = Fin.last m then 0 else plate n v m (next i) j) =
      (cell n v (i.val + 1) j.val : ℝ) / unit := by
  rcases (Fin.le_last i).eq_or_lt with rfl|a
  · rw [if_pos rfl, zero _ _ _ (by rw [Fin.val_last]; omega)]
    simp
  have l : i.val < m := a
  rw [if_neg a.ne, plate, right_val, if_pos l]

theorem rect_plate (h : n ≤ m) (i : Row m) (j : Axis m) (u : j.val < m + 1) :
    rect false (plate n v m) i j = (step n v i.val j.val : ℝ) / unit := by
  rw [rect, dix, next_cell h]
  simp only [plate, line, right_val, if_pos u, left_val, step, Bool.false_eq_true, false_and,
    if_false, add_zero, Int.cast_sub, Int.cast_mul, Int.cast_ofNat, Int.cast_ite, Int.cast_zero,
    show i = 0 ↔ i.val = 0 from Fin.ext_iff]
  split <;> ring

theorem source_lap (hg : Green g) (i : Row m) (j : Axis m) :
    rect false (strike g) i j = 2 * (if i.val = 0 ∧ j.val = 0 then 1 else 0) -
      (if i.val = 1 ∧ j.val = 0 then 1 else 0) := by
  have h : rect false g = mass 0 0 := funext fun a => funext (hg a)
  rw [rect_strike, h, strike, dix]
  have f : (0 : Row m) = next i → i = Fin.last m := by
    intro q
    have := congrArg Fin.val q
    rw [right_val, Fin.val_zero] at this
    apply Fin.ext
    rw [Fin.val_last]
    split at this <;> omega
  have vz : (if i = Fin.last m then 0 else mass 0 0 (next i) j) = 0 := by
    split
    · rfl
    next h₁ => rw [mass, if_neg (fun h₂ => h₁ (f h₂.1))]
  rw [vz, sub_zero]
  simp only [mass, show (0 : Row m) = i ↔ i.val = 0 from by rw [eq_comm, Fin.ext_iff]; rfl,
    show (0 : Axis m) = j ↔ j.val = 0 from by rw [eq_comm, Fin.ext_iff]; rfl,
    show (0 : Row m) = prev i ↔ i.val - 1 = 0 from by rw [eq_comm, Fin.ext_iff, left_val]; rfl,
    show i = 0 ↔ i.val = 0 from Fin.ext_iff]
  split_ifs <;> first | ring1 | omega

def upperField (g : Field m (m + 1)) (d : ℝ) (c b : ℤ) : Field m (m + 1) :=
  fun i j => ((c : ℝ) / 1000 * side g i j + d * bottom g i j) + (b : ℝ) / 1000 * strike g i j

theorem interior (hg : Green g) (d : ℝ) (c b : ℤ) (i : Row m) (j : Axis m)
    (u : j < j.rev) : rect false (upperField g d c b) i j =
      (source c b i.val j.val : ℝ) / unit := by
  unfold upperField
  rw [rect_add, rect_add, times, times, times, hg.side_lap, hg.bottom_lap, source_lap hg]
  simp only [mass, no_zero_rev u, and_false, if_false,
    show (0 : Row m) = i ↔ i.val = 0 from by rw [eq_comm, Fin.ext_iff]; rfl,
    show (0 : Axis m) = j ↔ j.val = 0 from by rw [eq_comm, Fin.ext_iff]; rfl,
    source, Int.cast_sub, Int.cast_add, Int.cast_ite, Int.cast_zero, Int.cast_mul]
  split_ifs <;> norm_num [tick, unit] <;> ring

end
end Fault.Grid.Panel

/- The maximum principle lifts every checked lower solution to the upper half of an arbitrary grid. -/
namespace Fault.Grid.Panel
open Rim

variable {m n k : ℕ}

noncomputable section
variable {v : Data} {c b : ℤ} {g : Field m (m + 1)} {t : Axis m}

theorem lift (h : check n c b v = true) (hg : Green g) (ht : t.rev = t)
    (u : n ≤ t.val) {d : ℝ} (p : ∀ i, 0 < upperField g d c b i t)
    (i : Row m) (j : Axis m) (q : j ≤ t) :
    (cell n v i.val j.val : ℝ) / unit < upperField g d c b i j := by
  have a := congrArg Fin.val ht
  rw [Fin.val_rev] at a
  have z : 1 ≤ n := by
    simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
    exact h.1
  apply sub_pos.mp
  apply cap_positive (F := fun i j => upperField g d c b i j - plate n v m i j) (t := t) _ _ _ _ q
  · intro x
    simpa only [plate, zero v _ _ (Or.inr u), Int.cast_zero, zero_div, sub_zero] using p x
  intro x y b
  have e : y < y.rev := b.trans (by simpa [ht] using Fin.rev_lt_rev.mpr b)
  have a' : y.val < t.val := b
  rw [rect_sub, sub_nonneg, interior hg _ _ _ _ _ e, rect_plate (by omega) _ _ (by omega)]
  exact div_le_div_of_nonneg_right (Int.cast_le.mpr (global h _ _)) (by norm_num [unit])

theorem control (hg : Green g) (ht : t.rev = t) {d : ℝ} (p : displacement g t 0 < d)
    (x : Row m) : strike g x t < d * bottom g x t := by
  simpa only [ht] using perturb hg ht p x (le_refl t)

theorem upper_line (h : check n c (-1000) v = true) (hg : Green g) (ht : t.rev = t)
    (u : n ≤ t.val) {d : ℝ} (p : displacement g t 0 < d)
    (i : Row m) (j : Axis m) (q : j ≤ t) :
    (cell n v i.val j.val : ℝ) / unit + strike g i j <
      ((c : ℝ) / 1000) * side g i j + d * bottom g i j := by
  have z (x) : 0 < upperField g d c (-1000) x t := by
    norm_num [upperField, side, ht]
    linarith only [control hg ht p x]
  have e := lift h hg ht u z i j q
  norm_num [upperField] at e
  linarith only [e]

end
end Fault.Grid.Panel

/- All source inequalities include the exterior neighbors. -/
namespace Fault.Grid.Panel
set_option maxHeartbeats 12000000
set_option maxRecDepth 50000

def core (i j : ℕ) : Prop := i = 0 ∧ j ≤ 3

instance (i j : ℕ) : Decidable (core i j) := by unfold core; infer_instance

private def values : Data :=
  [[-523808983464, -129626717134, -31240028333, -5862494648, 604118994, 1977330449, 1971494370, 1627048265,
    1237660621, 878671829, 559949073, 271988903],
   [208199766746, 36542143265, 10529098457, 7185930751, 6301640180, 5333708438, 4281598771, 3299038076,
     2444922393, 1717077626, 1089135567, 528006543],
   [111866140441, 57066424998, 29628348149, 17775479019, 12082802542, 8774264357, 6522154206, 4842582879,
     3525913255, 2455580721, 1551509030, 750901706],
   [70332229585, 50229068142, 33142390128, 22204834639, 15479826618, 11158392246, 8190170823, 6023225982,
     4360567031, 3027822979, 1910418129, 924091257],
   [48901480176, 40375227863, 30507309586, 22421642797, 16473277048, 12189307192, 9056910862, 6699583203,
     4865305913, 3384726040, 2138249256, 1035045198],
   [35996983085, 31863053554, 26089977561, 20501149918, 15802331591, 12068648617, 9148582234, 6852890058,
     5016347382, 3507526019, 2222807661, 1077840284],
   [27226415530, 24990025711, 21488397190, 17690647730, 14166250785, 11134373456, 8615879405, 6547047419,
     4839667543, 3406222996, 2167615092, 1053508282],
   [20692237799, 19382236574, 17182937764, 14606793032, 12037650368, 9686715022, 7633514515, 5879752676,
     4389052382, 3110083333, 1987921434, 968577758],
   [15468061297, 14663745028, 13254324265, 11515936271, 9690842639, 7941321755, 6351710964, 4949396391,
     3726705980, 2657136527, 1705409556, 832881321],
   [11048201070, 10550357982, 9654678002, 8511785151, 7268462167, 6036018399,
       4882611198, 3839415950, 2911238624, 2086347244, 1343698949, 657537976],
   [7126183936, 6834807832, 6302244615, 5608064171, 4835202484, 4051678482, 3303299483,
       2614417594, 1992485328, 1433314880, 925501023, 453571640],
   [3495542910, 3360444800, 3111428462, 2783024437, 2412605120, 2032193566, 1664490665,
       1322469618, 1010970218, 728925930, 471418629, 231247566]]

private def verified (v : Data) : Bool :=
  check 12 350 (-1000) v && (List.range 12).all fun i => (List.range 12).all fun j =>
    decide (0 ≤ cell 12 v i j ∨ core i j)

private theorem ready : verified values = true := by decide +kernel

theorem core_witness : ∃ v : Data, check 12 350 (-1000) v = true ∧
    ∀ i j, 0 ≤ cell 12 v i j ∨ core i j := by
  have h := ready
  simp only [verified, Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq] at h
  refine ⟨values, h.1, fun i j => ?_⟩
  by_cases a : i < 12 ∧ j < 12
  · exact h.2 _ a.1 _ a.2
  exact Or.inl (le_of_eq (zero values _ _ (by omega)).symm)

end Fault.Grid.Panel

/- All seven comparisons, uniformly in the grid order. -/
namespace Fault.Square.Beam
open Grid Finset Real

variable {m n k : ℕ}

open Rim Region

theorem controls {b : ℕ} {g : Grid.Field m (m + 1)} (hg : Green g) (p : Half m b)
    (h : 150 ≤ m + 2) : Nonempty (Tests g b) := by
  obtain ⟨a, c, d, e, f⟩ := row_order h
  obtain ⟨u, v⟩ := axis_ratios hg p h
  obtain ⟨q, r⟩ := left_ratios hg h
  obtain ⟨w, z⟩ := outer_ratios hg h
  exact ⟨⟨slack m, leftRow m, firstCut m, innerRow m, outerRow m,
    a, c, d, e, f, u, q, r, v, inner_ratio hg h, w, z⟩⟩

/-- An upper horizontal fault cannot imitate a lower horizontal fault on any odd grid
with at least 151 vertices along a side. The scale between current triples is arbitrary. -/
theorem no_horizontal_cross (ho : m % 2 = 1) (h : 150 ≤ m + 2) (s u : Site m)
    {t : ℝ} (ht : 0 < t) : ¬MatchShift (locate north s) (locate Region.south u) t := by
  obtain ⟨g, hg⟩ := green_exists m
  have p : Half m (m / 2) := ⟨by omega, by omega⟩
  obtain ⟨z⟩ := controls hg p h
  by_cases e : s = home m
  · subst s
    intro r
    have a := hg.not_lower p (boundary_large hg.dirichlet ho (by omega)) (Or.inl rfl) ht r
    cases a <;> contradiction
  exact exclude_ns hg p (by omega) (upper_local hg (by omega)) z ht e

end Fault.Square.Beam

/- Only twelve displaced-source offsets can enter an opposite-side vertical match. -/
namespace Fault.Grid.Panel
open Rim

variable {m n k : ℕ}

noncomputable section
open Region
variable {g : Field m (m + 1)} {s u : Site m} {t : ℝ}

theorem west_small (hg : Green g) (s : Site m) :
    extra (locate west s) - top g s.i s.j < strike g s.i s.j := by
  have e := hg s.i s.j
  change strike g s.i s.j + liftY g s.i s.j = _ at e
  have r := hg.side_pos s.i.rev s.upper
  rw [hg.west_extra, leftPerturb, Grid.near, top]
  unfold side at r
  linarith only [e, r, mass_nonneg (0 : Row m) (0 : Axis m) s.i s.j]

theorem transfer (hg : Green g) (p : Half m k) (ht : 0 < t)
    (h : MatchShift (locate west s) (locate east u) t) :
    top g s.i s.j = t * bottom g u.i u.j ∧
    side g s.i s.j = t * side g u.i u.j ∧
    t * side g u.i.rev u.j < strike g s.i s.j ∧
    coord g u.i u.j < 1 := by
  obtain ⟨a, b, e⟩ := h
  simp only [hg.table, pattern, X, Y, Z] at a b
  rw [← linear_identity] at b
  rw [hg.east_extra p.axis, Z, Y] at e
  refine ⟨b, a, ?_, ?_⟩
  · have q := west_small hg s
    rw [e, b] at q
    linarith only [q, mul_pos ht (hg.pulse_positive p.axis u.i u.upper)]
  apply (div_lt_one (hg.bottom_pos ..)).mpr
  apply lt_of_mul_lt_mul_left _ ht.le
  rw [← a, ← b, linear_identity]
  linarith only [hg.side_pos s.i.rev s.upper, hg.bottom_pos s.i s.j]

end
end Fault.Grid.Panel
