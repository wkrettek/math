import GridFault.Currents

/-!
# Folding the grid and reducing the even problem

The four choices of `Region` encode both a physical wire at a folded
site and a drive along a side. The table of absolute currents separates
three regions by the position of the largest entry.
-/

noncomputable section

/- Symmetrize about the middle row. In the upper part the resulting
field still has strictly positive two-by-two minors. -/
namespace Fault.Grid

variable {r s : ℕ}

def folded (f : Field r s) : Field r s := fun i j => f i j + f i j.rev

theorem fold_eq (f : Field r s) (i j) : folded f i j.rev = folded f i j := by
  simp [folded, add_comm]

theorem Green.folded_tp {f : Field r s} (hf : Green f)
    {i k : Row r} {j l t : Row s} (ht : t.rev = t)
    (ik : i < k) (jl : j < l) (lt : l ≤ t) :
    folded f k j * folded f i l < folded f i j * folded f k l := by
  let g := folded f
  have pos (a b) : 0 < g a b := add_pos (hf.pos _ _) (hf.pos _ _)
  have ht' : t < Fin.last s := by
    by_contra! h
    have e := le_antisymm (Fin.le_last _) h
    rw [e, Fin.rev_last] at ht
    have et : t = 0 := e.trans ht.symm
    rw [et] at lt
    exact not_lt_of_ge (lt.trans (Fin.zero_le _)) jl
  have eq (a b) (hb : b ≤ t) : rect false g a b = mass 0 0 a b := by
    have ne : (0 : Row s) ≠ b.rev := by
      intro e
      have h := congrArg Fin.rev e
      simp only [Fin.rev_zero, Fin.rev_rev] at h
      exact (lt_of_le_of_lt hb ht').ne h.symm
    change rect false (fun x y => f x y + flipY f x y) a b = _
    rw [rect_add, rect_flipY, hf, hf]
    simp [mass, ne]
  have e (a b c d) (ab : a < b) (cd : c < d) (dt : d ≤ t) :
      box false (wedge g g) a b c d = mass 0 0 a c * g b d := by
    have h₁ := ne_of_lt (lt_of_le_of_lt (Fin.zero_le a) ab)
    have h₂ := ne_of_lt (lt_of_le_of_lt (Fin.zero_le c) cd)
    have ct := cd.le.trans dt
    rw [box_wedge, eq _ _ ct, eq _ _ dt, eq _ _ ct, eq _ _ dt]
    simp [mass, h₁, h₂]
  apply sub_pos.mp
  apply box_pos false (wedge g g) true t _ _ _ _ _ i k j l ik (fun _ => jl) lt
  · intro a b c
    left
    have h (x) : g x (next t) = g x (prev t) := by
      unfold g
      rw [← fold_eq f x (prev t), rev_prev, ht]
    simp only [wedge, h]
  · intros; simp [wedge]
  · intros; simp [wedge, mul_comm]
  · intro a b c d ab cd dt
    rw [e _ _ _ _ ab (cd rfl) dt]
    exact mul_nonneg (mass_nonneg ..) (pos _ _).le
  · intro b d ab cd dt
    rw [e _ _ _ _ ab (cd rfl) dt]
    exact mul_pos (by simp [mass]) (pos _ _)

theorem path_sum_end (f : Row r → ℝ) :
    (∑ i, line true f i) = f 0 + f (Fin.last r) := by
  simp only [line, true_and, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [Fin.sum_univ_succ (fun i => f i - f (prev i)),
      Fin.sum_univ_castSucc (fun i => f i - f (next i))]
  simp only [prev_zero, prev_succ, next_cast, next_last, sub_self, zero_add, add_zero]
  rw [← Finset.sum_add_distrib]
  simp

private theorem axis_neighbor {j : Row s} (h : j < j.rev) :
    next j < (next j).rev ∨ next j = (next j).rev ∨ next j = j.rev := by
  have l := lt_next_bound h
  have b : (next j).val ≤ j.val + 1 := by
    unfold next
    split
    · exact le_rfl
    · exact Nat.le_succ _
  rw [Fin.lt_def, Fin.val_rev] at h
  rw [Fin.le_def, Fin.val_rev] at l
  rw [Fin.lt_def, Fin.val_rev, Fin.ext_iff, Fin.val_rev, Fin.ext_iff, Fin.val_rev]
  omega

private theorem half_positive (u : Field r s)
    (ha : ∀ i j, u i j.rev = -u i j)
    (hc : ∀ i j, j < j.rev → rect true u i j = mass 0 0 i j)
    (x : Row r) (y : Row s) (hy : y < y.rev) : 0 < u x y := by
  by_contra! hn
  obtain ⟨⟨i, j⟩, hj, lo, st⟩ := first_minimum
    (fun p : Row r × Row s => p.2 < p.2.rev)
    (fun p => u p.1 p.2) (fun p => p.1.val + p.2.val) (x, y) hy
  change j < j.rev at hj
  have neg : u i j ≤ 0 := (lo (x, y) hy).trans hn
  have jj : prev j < (prev j).rev :=
    lt_of_le_of_lt (prev_le j) (lt_of_lt_of_le hj (Fin.rev_le_rev.mpr (prev_le j)))
  have n : u i j ≤ u i (next j) := by
    rcases axis_neighbor hj with a | a | a
    · exact lo (i, next j) a
    · have e := ha i (next j)
      rw [← a] at e
      linarith
    · rw [a, ha]
      linarith
  have L := line_min (f := fun t => u t j) (i := i) true neg
    (lo (prev i, j) hj) (lo (next i, j) hj)
  have R := line_min (f := u i) (i := j) true neg (lo (i, prev j) jj) n
  have C := hc i j hj
  have H : 0 ≤ rect true u i j := C.symm ▸ mass_nonneg _ _ _ _
  unfold rect at H C
  have a := (L.2 (by linarith only [R.1, H])).1
  have b := (R.2 (by linarith only [L.1, H])).1
  have pi : i.val + j.val ≤ (prev i).val + j.val := st (prev i, j) hj a
  have pj : i.val + j.val ≤ i.val + (prev j).val := st (i, prev j) jj b
  have iz : i = 0 := by by_contra hi; have := prev_lt hi; omega
  have jz : j = 0 := by by_contra h; have := prev_lt h; omega
  subst i j
  simp only [mass, if_true, and_self] at C
  linarith only [L.1, R.1, C]

theorem Green.folded_drop {f : Field r (s + 1)} (hf : Green f)
    (i : Row r) (j : Row s) (hj : j < j.rev) :
    0 < diff (folded f i) j := by
  apply half_positive (fun x => diff (folded f x)) _ _ i j hj
  · intro a b
    simp only [diff]
    rw [← Fin.rev_succ, ← Fin.rev_castSucc, fold_eq, fold_eq]
    ring
  · intro a b hb
    rw [v_difference]
    have h (y : Row (s + 1)) : rect false (folded f) a y =
        mass 0 0 a y + mass 0 0 a y.rev := by
      change rect false (fun x t => f x t + flipY f x t) a y = _
      rw [rect_add, rect_flipY, hf, hf]
    have z (x : Row s) : (0 : Row (s + 1)) = x.castSucc ↔ (0 : Row s) = x := by
      rw [← Fin.castSucc_zero (n := s)]; exact Fin.castSucc_inj
    have ne := (ne_of_lt (lt_of_le_of_lt (Fin.zero_le b) hb))
    rw [h, h, Fin.rev_castSucc, Fin.rev_succ]
    simp only [mass, z, (Fin.succ_ne_zero b).symm, (Fin.succ_ne_zero b.rev).symm,
      ne, and_false, if_false, add_zero, sub_zero]

end Fault.Grid

/- The signature of the shifted terminal on the middle lines. The total
outward flux bounds its first ratio, and monotonicity bounds all the rest. -/
namespace Fault.Grid

variable {m : ℕ} {f : Field m (m + 1)} {t : Axis m}

theorem mid_nonzero (ht : t.rev = t) : t ≠ 0 := by
  intro h
  subst t
  rw [Fin.rev_zero] at ht
  have e := congrArg Fin.val ht
  simp at e

theorem mid_unique {u : Axis m} (ht : t.rev = t) (hu : u.rev = u) : t = u := by
  apply Fin.ext
  have a := congrArg Fin.val ht
  have b := congrArg Fin.val hu
  rw [Fin.val_rev] at a b
  omega

theorem Green.center_eq (hf : Green f) (ht : t.rev = t) (i) :
    strike f i t = -liftY f i t := by
  have h := hf i t
  have z := (mid_nonzero ht).symm
  change strike f i t + liftY f i t = _ at h
  simp only [mass, z, and_false, if_false] at h
  linarith

theorem Green.flux (hf : Green f) (ht : t.rev = t) (i) :
    strike f i t = folded f i (prev t) - folded f i t := by
  rw [hf.center_eq ht]
  simp only [liftY, line, folded, rev_prev, ht, Bool.false_eq_true, false_and, if_false]
  ring

theorem Green.strike_pos (hf : Green f) (ht : t.rev = t) (i) :
    0 < strike f i t := by
  rw [hf.flux ht]
  have hn := mid_nonzero ht
  induction t using Fin.cases with
  | zero => contradiction
  | succ j =>
    rw [prev_succ]
    apply hf.folded_drop i j
    rw [Fin.rev_succ] at ht
    have e := congrArg Fin.val ht
    change j.rev.val = j.val + 1 at e
    rw [Fin.lt_def, e]
    exact Nat.lt_succ_self _

def displacement (g : Field m (m + 1)) (p : Axis m) (i : Row m) :=
  strike g i p / top g i p

theorem Green.displacement_lt (hf : Green f) (ht : t.rev = t)
    {i k : Row m} (ik : i < k) : displacement f t k < displacement f t i := by
  have h := hf.folded_tp ht ik (prev_lt (mid_nonzero ht)) le_rfl
  have h₁ : strike f k t * f i t < strike f i t * f k t := by
    rw [hf.flux ht, hf.flux ht]
    have eq (x) : folded f x t = f x t + f x t := by rw [folded, ht]
    rw [eq, eq] at h ⊢
    linarith only [h]
  have h₂ : strike f k t * f i.rev t < strike f i t * f k.rev t := by
    apply lt_of_mul_lt_mul_right _ (hf.pos i t).le
    linarith only [mul_lt_mul_of_pos_right h₁ (hf.pos i.rev t),
      mul_lt_mul_of_pos_left (hf.mirror ik t t) (hf.strike_pos ht i)]
  apply (div_lt_div_iff₀ (hf.top_pos k t) (hf.top_pos i t)).mpr
  simpa only [top, mul_add] using add_lt_add h₁ h₂

theorem Green.displacement_range (hf : Green f) (ht : t.rev = t) (i) :
    0 < displacement f t i ∧ displacement f t i < 1 := by
  have ne : Fin.last m ≠ 0 := by
    intro h
    have e := congrArg Fin.val h
    have a := congrArg Fin.val ht
    rw [Fin.val_rev] at a
    rw [Fin.val_last, Fin.val_zero] at e
    omega
  have h : displacement f t 0 < 1 := by
    have hs : (∑ k, strike f k t) = top f 0 t := by
      rw [top, Fin.rev_zero]
      exact path_sum_end (fun k => f k t)
    apply (div_lt_one (hf.top_pos _ _)).mpr
    rw [← hs]
    exact Finset.single_lt_sum (f := fun k => strike f k t) ne
      (Finset.mem_univ _) (Finset.mem_univ _) (hf.strike_pos ht _)
      (fun k _ _ => (hf.strike_pos ht k).le)
  refine ⟨div_pos (hf.strike_pos ht i) (hf.top_pos _ _), ?_⟩
  rcases (Fin.zero_le i).eq_or_lt with he | he
  · rwa [← he]
  · exact (hf.displacement_lt ht he).trans h

theorem Green.displacement_inj (hf : Green f) (ht : t.rev = t) :
    Function.Injective (displacement f t) := by
  intro i k he
  rcases lt_trichotomy i k with h | h | h
  · exact ((hf.displacement_lt ht h).ne he.symm).elim
  · exact h
  · exact ((hf.displacement_lt ht h).ne he).elim

end Fault.Grid

/- A convenient partition of the edges off the middle lines. The labels
also index the four driving-point resistances taken along the four sides. -/
namespace Fault.Grid

variable {m : ℕ}

inductive Region
  | north | south | west | east
  deriving DecidableEq

open Region

def sides (m) : Region → Port (Node m)
  | north => (A m, B m)
  | west => (A m, C m)
  | east => (B m, D m)
  | south => (C m, D m)

/-- Reflect the row into the upper half, omitting the middle row if present. -/
structure Site (m : ℕ) where
  i : Row m
  j : Axis m
  upper : j < j.rev

def locate (r : Region) (s : Site m) : Edge m := match r with
  | north => .inl (s.i, s.j)
  | south => .inl (s.i, s.j.rev)
  | west => .inr (s.i, s.j)
  | east => .inr (s.i, s.j.rev)

def offAxis : Edge m → Prop
  | .inl (_, j) | .inr (_, j) => j ≠ j.rev

theorem every_region {e : Edge m} (h : offAxis e) :
    ∃ (r : Region) (s : Site m), e = locate r s := by
  rcases e with ⟨i, j⟩ | ⟨i, j⟩ <;> change j ≠ j.rev at h
  · rcases lt_or_gt_of_ne h with l | l
    · exact ⟨north, ⟨i, j, l⟩, rfl⟩
    · exact ⟨south, ⟨i, j.rev, by simpa⟩, by simp [locate]⟩
  · rcases lt_or_gt_of_ne h with l | l
    · exact ⟨west, ⟨i, j, l⟩, rfl⟩
    · exact ⟨east, ⟨i, j.rev, by simpa⟩, by simp [locate]⟩

theorem even_off (h : (m + 2) % 2 = 0) (e : Edge m) : offAxis e := by
  rcases e with ⟨i, j⟩ | ⟨i, j⟩ <;> change j ≠ j.rev <;>
    intro he <;> have hv := congrArg Fin.val he <;> rw [Fin.val_rev] at hv <;> omega

theorem locate_off (r) (s : Site m) : offAxis (locate r s) := by
  cases r <;> simp only [offAxis, locate, Fin.rev_rev] <;>
    first | exact s.upper.ne | exact s.upper.ne'

theorem locate_region (r t) (s u : Site m) (h : locate r s = locate t u) : r = t := by
  have h₁ := s.upper
  have h₂ := u.upper
  have a : s.j ≠ u.j.rev := by
    intro he
    rw [he, Fin.rev_rev] at h₁
    exact not_lt_of_ge h₁.le h₂
  have b : s.j.rev ≠ u.j := fun he => a (Fin.rev_eq_iff.mp he)
  cases r <;> cases t <;> simp_all only [locate, Sum.inl.injEq, Sum.inr.injEq,
    Prod.mk.injEq, a, b, and_false, reduceCtorEq]

/-- A permutation of the same four positive numbers in each region. -/
def pattern (x y v : ℝ) : Region → Region → ℝ
  | north, north | south, south | west, west | east, east => v + x + y
  | north, west | south, west | west, north | east, north => x
  | north, east | south, east | west, south | east, south => y
  | north, south | south, north | west, east | east, west => v

def magnitude (e : Edge m) (p : Region) := |flow (sides m p) e|

def X (f : Field m (m + 1)) (s : Site m) := side f s.i s.j
def Y (f : Field m (m + 1)) (s : Site m) := side f s.i.rev s.j
def Z (f : Field m (m + 1)) (s : Site m) := bottom f s.i s.j

theorem Green.table {f : Field m (m + 1)} (hf : Green f) (s : Site m) (r p : Region) :
    magnitude (locate r s) p = pattern (X f s) (Y f s) (Z f s) r p := by
  have a := hf.side_pos s.i s.upper
  have b := hf.side_pos s.i.rev s.upper
  have c := hf.top_pos s.i s.j
  have d : 0 < top f s.i s.j.rev := hf.bottom_pos s.i s.j
  have he := linear_identity f s.i s.j
  have h₁ : (A m).swap = A m := rfl
  have h₂ : (B m).swap = C m := rfl
  have h₃ : (C m).swap = B m := rfl
  have h₄ : (D m).swap = D m := rfl
  cases r <;> cases p <;>
    simp only [magnitude, locate, sides, flow_transpose, h₁, h₂, h₃, h₄,
      hf.AB, hf.AC, hf.BD, hf.CD, side_rev, abs_neg, abs_of_pos a, abs_of_pos b,
      abs_of_pos c, abs_of_pos d, pattern, X, Y, Z, bottom, Fin.rev_rev] <;> exact he

end Fault.Grid

namespace Fault.Grid
open Region

variable {m : ℕ}

/-- The absolute AB, AC, BD currents on e equal t times those on f. -/
def Match3 (e f : Edge m) (t : ℝ) : Prop :=
  magnitude e north = t * magnitude f north ∧
  magnitude e west = t * magnitude f west ∧
  magnitude e east = t * magnitude f east

private theorem proportional {r} {x y v a b c t : ℝ}
    (h : pattern x y v r north = t * pattern a b c r north ∧
         pattern x y v r west = t * pattern a b c r west ∧
         pattern x y v r east = t * pattern a b c r east) :
    x = t * a ∧ y = t * b ∧ v = t * c := by
  cases r <;> simp only [pattern] at h <;> obtain ⟨u, w, d⟩ := h <;>
    exact ⟨by linarith, by linarith, by linarith⟩

/-- The three side probes separate all sites within each region. -/
theorem region_unique {r} {s u : Site m} {t : ℝ} (ht : 0 < t)
    (he : Match3 (locate r s) (locate r u) t) : s = u := by
  obtain ⟨f, hf⟩ := green_exists m
  simp only [Match3, hf.table] at he
  obtain ⟨ha, hb, hc⟩ := proportional he
  have h : coord f s.i s.j = coord f u.i u.j := by
    change X f s / Z f s = X f u / Z f u
    rw [ha, hc, mul_div_mul_left _ _ ht.ne']
  have g : coord f s.i.rev s.j = coord f u.i.rev u.j := by
    simp only [coord, bottom_rev]
    change Y f s / Z f s = Y f u / Z f u
    rw [hb, hc, mul_div_mul_left _ _ ht.ne']
  have e := hf.inject s.upper u.upper h g
  cases s
  cases u
  simp only [Site.mk.injEq]
  exact e

/-- Off the middle lines, ambiguity with the three side probes requires
one lower horizontal edge and one edge in a different region. -/
theorem region_pair {r q} {s u : Site m} {t : ℝ} (ht : 0 < t)
    (he : Match3 (locate r s) (locate q u) t) :
    r = q ∧ s = u ∨ r ≠ q ∧ (r = south ∨ q = south) := by
  by_cases eq : r = q
  · subst q
    exact Or.inl ⟨rfl, region_unique ht he⟩
  refine Or.inr ⟨eq, ?_⟩
  obtain ⟨f, hf⟩ := green_exists m
  have a : 0 < X f s := hf.side_pos _ s.upper
  have b : 0 < Y f s := hf.side_pos _ s.upper
  have c : 0 < Z f s := hf.bottom_pos _ _
  have d : 0 < t * X f u := mul_pos ht (hf.side_pos _ u.upper)
  have g : 0 < t * Y f u := mul_pos ht (hf.side_pos _ u.upper)
  have h : 0 < t * Z f u := mul_pos ht (hf.bottom_pos _ _)
  cases r <;> cases q <;> simp <;> try exact eq rfl
  all_goals
    simp only [Match3, hf.table, pattern] at he
    obtain ⟨hn, hw, he⟩ := he
    linarith only [hn, hw, he, a, b, c, d, g, h]

theorem dominant (r : Region) (s : Site m) (q : Region) (h : q ≠ r) :
    magnitude (locate r s) q < magnitude (locate r s) r := by
  obtain ⟨f, hf⟩ := green_exists m
  have a : 0 < X f s := hf.side_pos _ s.upper
  have b : 0 < Y f s := hf.side_pos _ s.upper
  have c : 0 < Z f s := hf.bottom_pos _ _
  cases r <;> cases q <;> simp only [hf.table, pattern] <;>
    first | exact (h rfl).elim | linarith only [a, b, c]

theorem four_off_axis {e f : Edge m} (ha : offAxis e) (hb : offAxis f)
    {t : ℝ} (ht : 0 < t) (he : ∀ p, magnitude e p = t * magnitude f p) : e = f := by
  obtain ⟨r, s, rfl⟩ := every_region ha
  obtain ⟨q, u, rfl⟩ := every_region hb
  have eq : r = q := by
    by_contra hn
    have h := dominant r s q (Ne.symm hn)
    rw [he q, he r] at h
    exact (not_lt_of_ge (mul_lt_mul_of_pos_left (dominant q u r hn) ht).le) h
  subst q
  rw [region_unique (r := r) (s := s) (u := u) ht ⟨he _, he _, he _⟩]

theorem absolute_factor {I : Type} {x y : I → ℝ} {k : ℝ} (hk : 0 < k)
    (h : ∀ i, (x i)^2 = k * (y i)^2) (hy : ∃ i, y i ≠ 0) :
    ∃ t : ℝ, 0 < t ∧ ∀ i, |x i| = t * |y i| := by
  obtain ⟨j, hj⟩ := hy
  have h₀ : 0 < (x j)^2 := by rw [h]; exact mul_pos hk (sq_pos_of_ne_zero hj)
  have hx : x j ≠ 0 := fun eq => by rw [eq] at h₀; simp at h₀
  have ht : 0 < |x j| / |y j| := div_pos (abs_pos.mpr hx) (abs_pos.mpr hj)
  refine ⟨_, ht, fun i => (sq_eq_sq₀ (abs_nonneg _) (mul_nonneg ht.le (abs_nonneg _))).mp ?_⟩
  rw [mul_pow, div_pow, sq_abs, sq_abs, sq_abs, sq_abs, h, h, mul_div_cancel_right₀ _ (pow_ne_zero _ hj)]

theorem four_visible (e : Edge m) : ∃ p, flow (sides m p) e ≠ 0 := by
  rcases e with ⟨i, j⟩ | ⟨i, j⟩
  · exact ⟨north, (horizontal_positive (unit_spec (A m, B m)) i j).ne'⟩
  · refine ⟨west, ?_⟩
    rw [flow_transpose]
    exact (horizontal_positive (unit_spec (A m, B m)) i j).ne'

theorem side_criterion (m) :
    Identifies (link m) (sides m) ↔ Separates (fun e p => flow (sides m p) e) :=
  diagnosis_iff _ _ (robust m) _ (fun p => unit_spec (sides m p))

/-- Four fixed readings suffice at every even side length. -/
theorem four_even (he : (m + 2) % 2 = 0) : Identifies (link m) (sides m) := by
  apply (side_criterion m).mpr
  refine ⟨four_visible, ?_⟩
  intro e f k hk h
  obtain ⟨t, ht, hs⟩ := absolute_factor hk h (four_visible f)
  exact four_off_axis (even_off he _) (even_off he _) ht hs

theorem match_iff (he : (m + 2) % 2 = 0) (e f : Edge m) (t : ℝ) :
    Match3 e f t ↔ ∀ i, |current m e i| = t * |current m f i| := by
  simp only [Match3, magnitude, sides, flow_test]
  constructor
  · rintro ⟨a, b, c⟩ i
    unfold tests triple
    rw [if_pos he]
    split_ifs <;> assumption
  · intro h
    refine ⟨h 0, h 1, ?_⟩
    simpa [tests, triple, he] using h 2

/-- A two-region formulation of the entire remaining even-order question. -/
theorem even_reduction (he : (m + 2) % 2 = 0) :
    Claim m ↔ ∀ (r : Region) (s u : Site m) (t : ℝ), r ≠ south → 0 < t →
      ¬ Match3 (locate south s) (locate r u) t := by
  rw [remaining]
  constructor
  · intro h r s u t hr ht hm
    have eq := (match_iff he _ _ t).mp hm
    have heq := h (locate south s) (locate r u) (t^2) (sq_pos_of_pos ht) (fun i => by
      rw [← sq_abs (current m (locate south s) i), eq, mul_pow, sq_abs])
    exact hr (locate_region _ _ _ _ heq).symm
  · intro h e f k hk heq
    obtain ⟨t, ht, hs⟩ := absolute_factor hk heq (visible m f)
    obtain ⟨r, s, rfl⟩ := every_region (even_off he e)
    obtain ⟨q, u, rfl⟩ := every_region (even_off he f)
    have hm := (match_iff he _ _ t).mpr hs
    rcases region_pair ht hm with ⟨rfl, rfl⟩ | ⟨ne, hq⟩
    · rfl
    · rcases hq with rfl | rfl
      · exact (h _ _ _ _ ne.symm ht hm).elim
      · exfalso
        apply h r u s t⁻¹ ne (inv_pos.mpr ht)
        apply (match_iff he _ _ _).mpr
        intro i
        rw [hs, inv_mul_cancel_left₀ ht.ne']

end Fault.Grid
