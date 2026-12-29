import GridFault.Geometry.Transport

/-!
# Boundary comparisons and orientation of the displaced drive
-/

noncomputable section

/- Monotonicity on the right of the upper rectangle. -/
namespace Fault.Grid

variable {m k i j : ℕ} {g : Field m (m + 1)}

theorem Green.left_positive (hg : Green g) (a b) : 0 < leftPerturb g a b :=
  add_pos_of_nonneg_of_pos
    (rect_nonneg (f := Grid.near g) (kill := false)
      (fun i j => by rw [hg.near]; exact mass_nonneg ..) a b) (hg.pos ..)

theorem Green.end_value (hg : Green g) (a : 0 < m) (b : Axis m) :
    leftPerturb g (Fin.last m) b =
      3 * g (Fin.last m) b - g (prev (Fin.last m)) b + g 0 b.rev := by
  have eq := hg (Fin.last m) b
  have n : (0 : Row m) ≠ Fin.last m := by simp [a.ne']
  change line true (fun t => g t b) (Fin.last m) + liftY g (Fin.last m) b = _ at eq
  simp only [mass, n, Ne.symm n, false_and, if_false, line, next_last, true_and, if_true] at eq
  simp only [leftPerturb, Grid.near, Fin.rev_last]
  linarith

theorem Green.end_order (hg : Green g) (a : 0 < m) {l b : Axis m}
    (u : l < b) (v : b < b.rev) :
    leftPerturb g (Fin.last m) l / side g (Fin.last m) l <
    leftPerturb g (Fin.last m) b / side g (Fin.last m) b := by
  let i := Fin.last m
  have r := Fin.rev_lt_rev.mpr u
  have z := u.trans (v.trans r)
  have al := hg.pos i l
  have ab := hg.pos i b
  have n : i ≠ 0 := by simp [i, a.ne']
  have m₁ := hg.tp (prev_lt n) u
  have h₁ : leftPerturb g i l / g i l < leftPerturb g i b / g i b := by
    rw [div_lt_div_iff₀ al ab]
    unfold i
    rw [hg.end_value a, hg.end_value a]
    have h := mul_lt_mul_of_pos_left (hg.decreases i u) (hg.pos 0 b.rev)
    have t := mul_lt_mul_of_pos_right (hg.decreases 0 r) ab
    unfold i at *
    linarith only [m₁, h, t]
  have h₂ : side g i b / g i b < side g i l / g i l := by
    rw [div_lt_div_iff₀ ab al]
    unfold side
    have h := mul_lt_mul_of_pos_left (hg.decreases i u) (hg.pos i b.rev)
    have t := mul_lt_mul_of_pos_right (hg.decreases i r) ab
    linarith only [h, t]
  have c := div_pos (hg.side_pos i z) al
  have d := div_pos (hg.side_pos i v) ab
  change leftPerturb g i l / side g i l < leftPerturb g i b / side g i b
  have cmp := (div_lt_div_iff₀ c d).mpr ((mul_lt_mul_of_pos_right h₁ d).trans
    (mul_lt_mul_of_pos_left h₂ (div_pos (hg.left_positive ..) ab)))
  rwa [div_div_div_cancel_right₀ al.ne', div_div_div_cancel_right₀ ab.ne'] at cmp

end Fault.Grid

/- Expansion of the Dirichlet square Green function without a sine normalization formula. -/
namespace Fault.Square
open Finset

open Grid
variable {m : ℕ}

private theorem by_parts (f g : Row m → ℝ) :
    (∑ i, line true f i * g i) =
    (∑ i : Fin m, (f i.castSucc - f i.succ) * (g i.castSucc - g i.succ)) +
      f 0 * g 0 + f (Fin.last m) * g (Fin.last m) := by
  simp only [line, true_and, add_mul, sum_add_distrib, ite_mul, zero_mul, sum_ite_eq',
    mem_univ, if_true]
  rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc (fun i => (f i - f (next i)) * g i)]
  simp only [prev_zero, sub_self, zero_mul, zero_add, prev_succ, next_cast, next_last, add_zero]
  congr 2
  rw [← sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem orthogonal (f g : Row m → ℝ) {a b : ℝ} (ha : ∀ i, line true f i = a * f i)
    (hb : ∀ i, line true g i = b * g i) (ne : a ≠ b) : ∑ i, f i * g i = 0 := by
  have e : ∑ i, line true f i * g i = ∑ i, line true g i * f i := by
    rw [by_parts, by_parts]
    simp only [mul_comm]
  simp only [ha, hb, mul_assoc, ← mul_sum] at e
  simp_rw [mul_comm (g _) (f _)] at e
  exact (mul_eq_zero.mp (show (a - b) * (∑ i, f i * g i) = 0 by rw [sub_mul, e, sub_self])).resolve_left
    (sub_ne_zero.mpr ne)

theorem line_sum (f : Field m m) (i : Row m) :
    line true (fun j => ∑ k, f j k) i = ∑ k, line true (fun j => f j k) i := by
  simp only [line, true_and]
  split_ifs <;> simp only [sum_add_distrib, sum_sub_distrib, sum_const_zero, add_zero]

def source (m : ℕ) (i : Row m) : ℝ := if 0 = i then 1 else 0

structure Modes (x y : Field m m) (a : Row m → ℝ) : Prop where
  symm : ∀ i k, x i k = x k i
  single : ∀ i, i ≠ 0 → a i ≠ a 0
  regular : 0 < x 0 0
  eigen : ∀ k i, line true (fun z => x z k) i = a k * x i k
  spread : ∀ k j, a k * y j k + line true (fun z => y z k) j = x 0 k * source m j

def weight (x : Field m m) := ∑ k, x 0 k * x 0 k
def sumMode (x y : Field m m) : Field m m := fun i j => ∑ k, x i k * y j k

variable {s x y : Field m m} {a : Row m → ℝ}

theorem Modes.weight_pos (h : Modes x y a) : 0 < weight x :=
  sum_pos' (fun _ _ => mul_self_nonneg _) ⟨0, mem_univ _, mul_pos h.regular h.regular⟩

theorem Modes.delta (h : Modes x y a) (i) : ∑ k, x i k * x 0 k = weight x * source m i := by
  by_cases hi : i = 0
  · subst i
    simp [weight, source]
  have e := orthogonal _ _ (h.eigen i) (h.eigen 0) (h.single i hi)
  simp_rw [h.symm i, h.symm 0]
  simpa [source, Ne.symm hi] using e

theorem Modes.loads (h : Modes x y a) (i j) :
    rect true (sumMode x y) i j = weight x * mass 0 0 i j := by
  have z (k) : line true (fun t => x t k * y j k) i + line true (fun t => x i k * y t k) j =
      x i k * x 0 k * source m j := by
    rw [line_mul, line_mul', h.eigen]
    linarith only [congrArg (fun z => x i k * z) (h.spread k j)]
  unfold rect sumMode
  rw [line_sum (fun t k => x t k * y j k), line_sum (fun t k => x i k * y t k), ← sum_add_distrib]
  simp_rw [z]
  rw [← sum_mul, h.delta]
  simp only [mass, source]
  split_ifs <;> first | ring1 | tauto

theorem Modes.expansion (h : Modes x y a) (hs : Kernel true s) (i j) :
    (∑ k, x i k * y j k) = weight x * s i j := by
  have e : sumMode x y = fun i j => weight x * s i j := by
    apply rect_unique (d := true)
    intro b c
    rw [h.loads]
    change _ = line true (fun t => weight x * s t c) b +
      line true (fun t => weight x * s b t) c
    rw [line_mul', line_mul', ← mul_add, ← hs]
    rfl
  exact congrFun (congrFun e i) j

theorem kernel_symm (hs : Kernel true s) (i j) : s i j = s j i := by
  have e : s = fun i j => s j i := by
    apply rect_unique (d := true)
    intro b c
    have z : rect true (fun i j => s j i) b c = rect true s c b := add_comm ..
    rw [z, hs, hs]
    simp [mass, and_comm]
  exact congrFun (congrFun e i) j

end Fault.Square

/- The ED drive has precisely one reversed current. -/
namespace Fault.Grid

variable {m : ℕ} {g : Field m (m + 1)}

theorem next_first : next (0 : Axis m) = 1 := by
  simpa using next_cast (0 : Row m)

theorem at_origin (m : ℕ) :
    flow (E m, D m) (.inl (0, 0)) + flow (E m, D m) (.inr (0, 0)) = 0 := by
  have e := (balance _ _).mp (unit_spec (E m, D m)) (0, 0)
  simp only [lap, prev_zero, next_first, sub_self, zero_add, supply, E, D, Prod.mk.injEq] at e
  simp at e
  exact e

theorem Green.origin (hg : Green g) :
    2 * (g 0 0 + g (Fin.last m) (Fin.last (m + 1))) = 1 := by
  have e := at_origin m
  have q := hg 0 0
  change strike g 0 0 + liftY g 0 0 = _ at q
  simp only [hg.ED, hg.EDv, Fin.rev_zero] at e
  simp [mass] at q
  linarith

theorem shifted_vertical (m : ℕ) (i j) : 0 < flow (E m, D m) (.inr (i, j)) := by
  obtain ⟨g, hg⟩ := green_exists m
  rw [hg.EDv]
  have a := hg.left_positive i j
  unfold leftPerturb Grid.near at a
  linarith only [a]

theorem shifted_first (m : ℕ) : flow (E m, D m) (.inl (0, 0)) < 0 := by
  linarith only [at_origin m, shifted_vertical m 0 0]

theorem Green.at_top (hg : Green g) {i : Row m} (a : i ≠ 0) :
    0 < flow (E m, D m) (.inl (i, 0)) := by
  have z := hg i 0
  change strike g i 0 + line false (g i) 0 = _ at z
  simp [mass, line, Ne.symm a, next_first] at z
  rw [hg.ED]
  have q := hg.decreases i (Fin.succ_pos (0 : Row m))
  change g i 1 < g i 0 at q
  linarith only [z, q, hg.pos i 0, hg.pos i.rev (0 : Axis m).rev]

theorem Kernel.start {s : Field m m} (hs : Kernel true s) (h : 0 < m) :
    s 0 (next 0) = 2 * s 0 0 - 1 / 2 := by
  have ne : (0 : Row m) ≠ Fin.last m := by simp [h.ne']
  have e := hs 0 0
  simp [rect, line, ne, mass] at e
  linarith only [e, Square.kernel_symm hs (next 0) 0]

theorem Green.at_second (hg : Green g) (h : 0 < m) :
    flow (E m, D m) (.inl (0, 1)) =
      g (Fin.last m) (1 : Axis m).rev - g (Fin.last m) (Fin.last (m + 1)) := by
  have a := hg.dirichlet.start h
  have z : (next (0 : Row m)).castSucc = (1 : Axis m) := by
    rw [← next_first]
    simp [next, h]
  have e := hg 0 1
  change strike g 0 1 + line false (g 0) 1 = _ at e
  have p : prev (1 : Axis m) = 0 := prev_succ (0 : Row m)
  have f : (next (0 : Row m)).succ = next (1 : Axis m) := z ▸ (next_cast _).symm
  have v : (0 : Row m).succ = (1 : Axis m) := rfl
  simp only [diff, z, f, Fin.castSucc_zero, v] at a
  simp [line, p, mass] at e
  rw [hg.ED, Fin.rev_zero]
  linarith only [a, e, hg.origin]

private theorem downward_positive {F : Field m (m + 1)}
    (top₀ : ∀ i, i ≠ 0 → 0 < F i 0)
    (second : 0 < F 0 1)
    (eq : ∀ i j, j ≠ 0 → 0 ≤ rect false F i j)
    (x y) (except : x ≠ 0 ∨ y ≠ 0) : 0 < F x y := by
  by_contra! neg
  obtain ⟨⟨i, j⟩, hj, lo, st⟩ := first_minimum
    (fun p : Row m × Axis m => p.1 ≠ 0 ∨ p.2 ≠ 0)
    (fun p => F p.1 p.2) (fun p => p.2.val) (x, y) except
  change i ≠ 0 ∨ j ≠ 0 at hj
  have ne : F i j ≤ 0 := (lo (x, y) except).trans neg
  have jz : j ≠ 0 := by
    intro h
    subst j
    exact not_lt_of_ge ne (top₀ i (hj.resolve_right (not_not.mpr rfl)))
  have nz : i ≠ 0 ∨ prev j ≠ 0 := by
    by_cases hi : i = 0
    · subst i
      right
      intro h
      induction j using Fin.cases with
      | zero => contradiction
      | succ z =>
        rw [prev_succ, ← Fin.castSucc_zero (n := m), Fin.castSucc_inj] at h
        subst z
        exact not_lt_of_ge ne second
    · exact .inl hi
  have jn : next j ≠ 0 := (lt_of_lt_of_le (Fin.pos_of_ne_zero jz) (le_next j)).ne'
  have a (v) : F i j ≤ F v j := lo (v, j) (.inr jz)
  have p : F i j ≤ F i (prev j) := lo (i, prev j) nz
  have q : F i j ≤ F i (next j) := lo (i, next j) (.inr jn)
  have u := (line_min (f := fun t => F t j) (i := i) true ne (a _) (a _)).1
  have v := line_min (f := F i) (i := j) false ne p q
  have b := eq i j jz
  unfold rect at b
  have ct : j.val ≤ (prev j).val := st (i, prev j) nz (v.2 (by linarith)).1
  exact not_lt_of_ge (show j ≤ prev j from ct) (prev_lt jz)

theorem shifted_horizontal (h : 0 < m) (x : Row m) (y : Axis m)
    (except : x ≠ 0 ∨ y ≠ 0) : 0 < flow (E m, D m) (.inl (x, y)) := by
  obtain ⟨g, hg⟩ := green_exists m
  apply downward_positive (F := fun i j => flow (E m, D m) (.inl (i, j))) (fun _ => hg.at_top) _ _ x y except
  · dsimp only
    rw [hg.at_second h]
    apply sub_pos.mpr
    rw [← Fin.rev_zero]
    exact hg.decreases _ (Fin.rev_lt_rev.mpr (Fin.succ_pos (0 : Row m)))
  · intro i j a
    change 0 ≤ rect false (hor (unit (E m, D m))) i j
    rw [h_difference, (balance _ _).mp (unit_spec _), (balance _ _).mp (unit_spec _)]
    rw [show supply (E m, D m) (i.castSucc, j) (1 : ℝ) - supply (E m, D m) (i.succ, j) 1 =
      push (E m) i j - push (D m) i j by simp only [supply, push]; ring]
    rw [D, eastPush]
    have z : push (E m) i j = 0 := by simp [push, E, Ne.symm a]
    rw [z, sub_neg_eq_add, zero_add]
    exact mass_nonneg ..

end Fault.Grid
