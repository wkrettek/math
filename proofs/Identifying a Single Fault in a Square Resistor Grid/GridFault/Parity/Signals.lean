import GridFault.Geometry.Edge
import GridFault.Parity.Residues

/-!
# Reflected signals, signs and the separation criterion
-/

noncomputable section

/- Separating the normalized pairs using odd prime divisors of the denominators. -/
namespace Fault.Arithmetic

def Seen (p : ℕ) (x y : ℝ) := Modulo p 1 x 0 ∧ Modulo p 1 y 0

def Marked (P : ℕ → Prop) (n c x y : ℝ) :=
  (Plain c x y ∧ ((∃ p, P p ∧ Seen p x y) ∨ Hidden n x y ∨ Corner c x y)) ∨
  (Thin n x y ∧ ∀ p, P p → Seen p x y)

variable {P : ℕ → Prop} {p : ℕ} {n c x y a b : ℝ}

theorem Seen.along (hp : ¬ (p : ℤ) ∣ 2) (h : Seen p x y) (f : Seen p a b)
    (e : x = a + 2) : False := by
  have t := h.1.sub f.1
  rw [show x - a = 2 by linarith only [e]] at t
  have r : Modulo p 1 2 2 := by simpa using Modulo.int p 1 2
  exact r.impossible t (by simpa using hp)

theorem Seen.across (hp : ¬ (p : ℤ) ∣ 2) (h : Seen p x y) (f : Seen p a b)
    (e : Across x y a b) : False := by
  have t := h.2.mul f.1
  have r : ¬ (p : ℤ) ∣ 1 := fun d => hp (dvd_trans d (one_dvd 2))
  rcases e.1 with g | g <;> rw [g] at t
  · exact (Modulo.one _ _).impossible t (by simpa using r)
  · exact (Modulo.one _ _).neg.impossible t (by simpa using r)

structure Palette (P : ℕ → Prop) (n : ℝ) : Prop where
  nz : n ≠ 0
  even : Modulo 2 1 n 0
  some : ∃ p, P p
  odd : ∀ p, P p → ¬ (p : ℤ) ∣ 2

theorem Palette.conflict (q : Palette P n) (h : Thin n x y) (f : Marked P n c a b)
    (g : ∀ p, P p → Seen p x y) (e : x = a + 2 ∨ a = x + 2) (d : y = b) : False := by
  suffices ∃ p, P p ∧ Seen p a b by
    obtain ⟨p, hp, t⟩ := this
    rcases e with e | e
    · exact (g p hp).along (q.odd p hp) t e
    · exact t.along (q.odd p hp) (g p hp) e
  rcases f with ⟨_, s|s|s⟩ | ⟨_, k⟩
  · exact s
  · exact (thin_hidden q.nz h s e d).elim
  · exact (thin_corner q.even h s e d).elim
  · obtain ⟨p, hp⟩ := q.some
    exact ⟨p, hp, k p hp⟩

theorem Palette.along (q : Palette P n) (h : Marked P n c x y) (f : Marked P n c a b)
    (e : x = a + 2) (d : y = b) : False := by
  rcases h with ⟨h, g⟩ | ⟨h, g⟩
  · rcases f with ⟨f, _⟩ | ⟨f, r⟩
    · exact plain_along h f e d
    · exact q.conflict f (.inl ⟨h, g⟩) r (.inr e) d.symm
  · exact q.conflict h f g (.inl e) d

theorem Palette.across (q : Palette P n) (h : Marked P n c x y) (f : Marked P n c a b)
    (e : Across x y a b) : False := by
  rcases h with ⟨h, _⟩ | ⟨h, g⟩ <;> rcases f with ⟨f, _⟩ | ⟨f, r⟩
  · exact plain_across h f e
  · exact thin_vertical q.even h f e
  · exact thin_horizontal q.even h f e
  · obtain ⟨p, hp⟩ := q.some
    exact (g p hp).across (q.odd p hp) (r p hp) e

end Fault.Arithmetic

/- Combining the quarter-grid information, allowing either horizontal reflection. -/
namespace Fault.Arithmetic

variable {n c x y : ℝ} {P : ℕ → Prop} {i j : ℕ}

theorem Seen.flip {p} (q : Seen p x y) : Seen p x (-y) :=
  ⟨q.1, by simpa using q.2.neg⟩

theorem Marked.flip (q : Marked P n c x y) : Marked P n c x (-y) := by
  have corner (e : Corner c x y) : Corner c x (-y) := by
    obtain ⟨e, l, w, u, z⟩ := e
    obtain ⟨k, hk, h⟩ := z
    exact ⟨e, l, by rwa [abs_neg], u, -k - 1, hk.neg.sub (Regular.one _), by norm_num at *; linarith⟩
  rcases q with ⟨q, v⟩| ⟨⟨z, r, h, t, e⟩, g⟩
  · left
    constructor
    · rcases q with ⟨a, b⟩|q
      · exact Or.inl ⟨a, by simpa using b.neg⟩
      · exact Or.inr (corner q)
    rcases v with ⟨p, h, s⟩| ⟨h, w, e, t⟩|v
    · exact Or.inl ⟨p, h, s.flip⟩
    · right; left
      refine ⟨h, -w, by rw [e]; ring, ?_⟩
      rcases t with r | ⟨r, a, b⟩
      · left; simpa using r.neg
      · exact Or.inr ⟨-r, a.neg, by omega⟩
    · exact Or.inr (Or.inr (corner v))
  · exact Or.inr ⟨⟨-z, -r, h.neg, by omega, by rw [e]; ring⟩, fun p a => (g p a).flip⟩

theorem Dossier.mark {d} (q : Dossier d n c i j x y)
    (any : ¬ Miss d i j → ∃ p, P p ∧ Seen p x y)
    (both : i % 4 = 2 → ∀ p, P p → Seen p x y) : Marked P n c x y := by
  rcases q with ⟨b, t⟩ | ⟨b, t⟩
  · by_cases h : Miss d i j
    · exact Or.inl ⟨b, Or.inr (t h)⟩
    · exact Or.inl ⟨b, Or.inl (any h)⟩
  · exact Or.inr ⟨b, both t⟩

def Spectrum (P : ℕ → Prop) (d : ℕ) (H V T : Columns) :=
  ∀ i, 1 ≤ i → i ≤ d → ∀ j, j < d →
    (¬ Miss d i j → ∃ p, P p ∧ Seen p (H i j / T i j) (V i j / T i j)) ∧
    (i % 4 = 2 → ∀ p, P p → Seen p (H i j / T i j) (V i j / T i j))

theorem Classified.combine {d} {H V T} (a : Classified d H V T) (b : Spectrum P d H V T)
    (l : 1 ≤ i) (u : i ≤ d) (v : j < d) :
    Marked P (2 * (d : ℝ)) (H 1 0 / T 1 0) (H i j / T i j) (V i j / T i j) :=
  (a i l u j v).mark (b i l u j v).1 (b i l u j v).2

end Fault.Arithmetic

/- Fold the even rectangle both ways, retaining the source column as a ghost. -/
namespace Fault.Grid

open Arithmetic

variable {m d : ℕ} {f : Field m (m + 1)} {x y : ℝ}

def blend (f : Field m (m + 1)) (x y : ℝ) : Field m (m + 1) := fun i j =>
  (f i j + x * flipX f i j + y * flipY f i j + (x * y) * flipY (flipX f) i j) * (1 / 2)

theorem blend_x (f : Field m (m + 1)) (hx : x * x = 1) (y : ℝ) (i j) :
    blend f x y i.rev j = x * blend f x y i j := by
  simp only [blend, flipX, flipY, Fin.rev_rev]
  linarith only [congrArg (fun t => t * (f i.rev j + y * f i.rev j.rev)) hx]

theorem blend_y (f : Field m (m + 1)) (x : ℝ) (hy : y * y = 1) (i j) :
    blend f x y i j.rev = y * blend f x y i j := by
  simp only [blend, flipX, flipY, Fin.rev_rev]
  linarith only [congrArg (fun t => t * (f i j.rev + x * f i.rev j.rev)) hy]

theorem rect_smul {s} (f : Field m s) (c : ℝ) (i j) :
    rect false (fun a b => c * f a b) i j = c * rect false f i j := by
  simp only [rect, line_mul', mul_add]

theorem rect_smul' {s} (f : Field m s) (c : ℝ) (i j) :
    rect false (fun a b => f a b * c) i j = rect false f i j * c := by
  simp only [rect, line_mul, add_mul]

theorem Green.blend (g : Green f) (x y : ℝ) (i j) :
    rect false (Grid.blend f x y) i j =
      (mass 0 0 i j + x * mass 0 0 i.rev j + y * mass 0 0 i j.rev +
       x * y * mass 0 0 i.rev j.rev) * (1 / 2) := by
  unfold Grid.blend
  unfold Green at g
  simp only [rect_smul', rect_add, rect_smul, rect_flipY, rect_flipX, g]

def wired (f : Field m (m + 1)) (x y : ℝ) : Columns := fun i j =>
  if i = 0 then (if j = 0 then 1 / 2 else 0) else sample (blend f x y) (i - 1) j

theorem wired_succ (f : Field m (m + 1)) (x y : ℝ) (i j) :
    wired f x y (i + 1) j = blend f x y (ix m i) (ix (m + 1) j) := by
  simp [wired, sample]

theorem wired_fin (f : Field m (m + 1)) (x y : ℝ) (i : Row m) (j : Axis m) :
    wired f x y (i.val + 1) j.val = blend f x y i j := by
  rw [wired_succ, ix_fin, ix_fin]

private theorem top_right (g : Green f) (x y : ℝ) {i j : ℕ}
    (a : i < m) (b : j < m + 1) :
    rect false (blend f x y) (ix m i) (ix (m + 1) j) =
      if i = 0 ∧ j = 0 then 1 / 2 else 0 := by
  have u : 0 = ix m i ↔ i = 0 := by rw [Fin.ext_iff, ix_val a.le, Fin.val_zero, eq_comm]
  have v : 0 = ix (m + 1) j ↔ j = 0 := by rw [Fin.ext_iff, ix_val b.le, Fin.val_zero, eq_comm]
  have w : 0 ≠ (ix m i).rev := by rw [Ne, Fin.ext_iff, Fin.val_rev, ix_val a.le, Fin.val_zero]; omega
  have z : 0 ≠ (ix (m + 1) j).rev := by
    rw [Ne, Fin.ext_iff, Fin.val_rev, ix_val b.le, Fin.val_zero]; omega
  rw [g.blend]
  simp [mass, w, z, u, v]

private theorem wired_advance (g : Green f) (x y : ℝ) {i j : ℕ}
    (a : i < m) (b : j < m + 1) :
    wired f x y (i + 1 + 1) j + wired f x y i j + wired f x y (i + 1) (j - 1) +
      wired f x y (i + 1) (j + 1) = 4 * wired f x y (i + 1) j := by
  have w : ix m i ≠ Fin.last m := by rw [Ne, Fin.ext_iff, ix_val a.le, Fin.val_last]; omega
  have u : ix m i = 0 ↔ i = 0 := by rw [Fin.ext_iff, ix_val a.le, Fin.val_zero]
  have e := top_right g x y a b
  simp only [rect, line, true_and, Bool.false_eq_true, false_and, if_false, ix_prev a.le,
    ix_prev b.le, ix_next a, ix_next b, w, u] at e
  simp only [wired_succ, wired, sample]
  by_cases hi : i = 0
  · subst i
    by_cases hj : j = 0 <;> simp [hj] at e ⊢ <;> linarith
  · simp [hi] at e ⊢
    linarith

theorem Green.wire (g : Green f) (h : m + 2 = 2 * d) (hd : 2 ≤ d)
    (hx : x * x = 1) (hy : y * y = 1) : Wire d x y (wired f x y) := by
  have gate (i j) (a : 1 ≤ i) (b : i ≤ d) (c : j < d) :
      wired f x y (i + 1) j + wired f x y (i - 1) j + wired f x y i (j - 1) +
        (if j + 1 < d then wired f x y i (j + 1) else y * wired f x y i j) =
        4 * wired f x y i j := by
    have r : (if j + 1 < d then wired f x y i (j + 1) else y * wired f x y i j) =
        wired f x y i (j + 1) := by
      split
      · rfl
      · have rev : ix (m + 1) (j + 1) = (ix (m + 1) j).rev := by
          rw [Fin.ext_iff, Fin.val_rev, ix_val (by omega : j + 1 ≤ m + 1), ix_val (by omega : j ≤ m + 1)]
          omega
        simp only [wired, if_neg (by omega : i ≠ 0), sample, rev, blend_y _ _ hy]
    rw [r]
    simpa only [Nat.sub_add_cancel a] using wired_advance g x y
      (by omega : i - 1 < m) (by omega : j < m + 1)
  have mid : (ix m (d - 1)).rev = ix m (d - 1) := by
    rw [Fin.ext_iff, Fin.val_rev, ix_val (by omega : d - 1 ≤ m)]
    omega
  refine ⟨fun _ _ => rfl, fun i a b j c => gate i j a b.le c, ?_, ?_⟩
  · intro e j _
    have p := blend_x f hx y (ix m (d - 1)) (ix (m + 1) j)
    rw [mid, e] at p
    simp only [wired, if_neg (by omega : d ≠ 0), sample, e]
    linarith only [p]
  · intro e j c
    have r : ix m d = (ix m (d - 1 - 1)).rev := by
      rw [Fin.ext_iff, Fin.val_rev, ix_val (by omega : d ≤ m), ix_val (by omega : d - 1 - 1 ≤ m)]
      omega
    have u : wired f x y (d + 1) j = wired f x y (d - 1) j := by
      rw [wired_succ, r, blend_x _ hx]
      simp only [wired, if_neg (by omega : d - 1 ≠ 0), sample, e, one_mul]
    have a := gate d j (by omega) le_rfl c
    rw [u, ← two_mul] at a
    exact a

end Fault.Grid

namespace Fault.Grid

open Arithmetic

variable {m d : ℕ} {f : Field m (m + 1)}

theorem blend_h (f : Field m (m + 1)) (i j) :
    blend f 1 1 i j = (2 * bottom f i j + side f i j + side f i.rev j) / 2 := by
  simp only [blend, flipX, flipY, bottom, top, side]
  ring

theorem blend_v (f : Field m (m + 1)) (i j) :
    blend f (-1) (-1) i j = (side f i j - side f i.rev j) / 2 := by
  simp only [blend, flipX, flipY, side]
  ring

theorem blend_t (f : Field m (m + 1)) (i j) :
    blend f 1 (-1) i j = (side f i j + side f i.rev j) / 2 := by
  simp only [blend, flipX, flipY, side]
  ring

theorem Green.component_corner (g : Green f) (hm : 0 < m) :
    wired f 1 (-1) 1 0 = 1 / 4 ∧
      wired f 1 1 1 0 + wired f (-1) (-1) 1 0 = 1 / 2 ∧
      1 / 4 < wired f 1 1 1 0 ∧ 0 < wired f (-1) (-1) 1 0 := by
  have flux (p : Port (Node m)) : flow p (.inl (0, 0)) + flow p (.inr (0, 0)) =
      supply p (A m) 1 := by
    have e := (balance _ _).mp (unit_spec p) (0, 0)
    simp only [lap, prev_zero, next_first, sub_self, zero_add] at e
    exact e
  have u : top f 0 0 + side f 0 0 = 1 := by
    have q := flux (A m, B m)
    rw [flow_transpose, g.AB, show (A m).swap = A m from rfl,
      show (B m).swap = C m from rfl, g.AC] at q
    simpa [supply, A, B] using q
  have w : bottom f 0 0 + -side f (0 : Row m).rev 0 = 0 := by
    have q := flux (C m, D m)
    rw [flow_transpose, g.CD, show (C m).swap = B m from rfl,
      show (D m).swap = D m from rfl, g.BD] at q
    simpa [supply, A, C, D] using q
  have z := linear_identity f 0 0
  have b := g.bottom_pos 0 0
  have a : side f (0 : Row m).rev 0 < side f 0 0 := by
    have q := g.coord_x (show (0 : Row m) < (0 : Row m).rev by rw [Fin.rev_zero]; exact hm)
      (show (0 : Axis m) < (0 : Axis m).rev by rw [Fin.rev_zero]; exact Nat.succ_pos _)
    rw [coord, coord, bottom_rev] at q
    exact (div_lt_div_iff_of_pos_right b).mp q
  simp only [wired, one_ne_zero, if_false, Nat.sub_self, sample, ix_zero, blend_t, blend_h, blend_v]
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

theorem Green.quarter (g : Green f) (h : m + 2 = 2 * d) (hd : 2 ≤ d) :
    Quarter d (wired f 1 1) (wired f (-1) (-1)) (wired f 1 (-1)) := by
  refine ⟨g.wire h hd (by norm_num) (by norm_num), g.wire h hd (by norm_num) (by norm_num),
    g.wire h hd (by norm_num) (by norm_num), g.component_corner (by omega), ?_⟩
  intro i a _ j b
  have p : ix (m + 1) j < (ix (m + 1) j).rev := by
    rw [Fin.lt_def, Fin.val_rev, ix_val (by omega : j ≤ m + 1)]
    omega
  simp only [wired, if_neg (by omega : i ≠ 0), sample, blend_t]
  exact half_pos (add_pos (g.side_pos _ p) (g.side_pos _ p))

end Fault.Grid

/- Passing from actual currents to the normalized coordinates. -/
namespace Fault.Grid

open Region Arithmetic

variable {m : ℕ} {f : Field m (m + 1)} {s u : Site m} {t : ℝ}

def radial (f : Field m (m + 1)) (s : Site m) :=
  (2 * Z f s + X f s + Y f s) / (X f s + Y f s)

def axial (f : Field m (m + 1)) (s : Site m) :=
  (X f s - Y f s) / (X f s + Y f s)

theorem Green.sum_pos (g : Green f) (s : Site m) : 0 < X f s + Y f s :=
  add_pos (g.side_pos _ s.upper) (g.side_pos _ s.upper)

theorem Green.along (g : Green f) (ht : 0 < t)
    (e : Match3 (locate south s) (locate north u) t) :
    radial f s = radial f u + 2 ∧ axial f s = axial f u := by
  simp only [Match3, g.table, pattern] at e
  obtain ⟨a, b, c⟩ := e
  have h := (g.sum_pos u).ne'
  have k : t * X f u + t * Y f u ≠ 0 := by rw [← mul_add]; exact mul_ne_zero ht.ne' h
  simp only [radial, axial, a, b, c]
  constructor <;> field_simp <;> ring

theorem Green.across (g : Green f) {r : Region} (hr : r = west ∨ r = east)
    (e : Match3 (locate south s) (locate r u) t) :
    Across (radial f s) (axial f s) (radial f u) (axial f u) := by
  have h := (g.sum_pos u).ne'
  have k := (g.sum_pos s).ne'
  rcases hr with rfl | rfl <;> simp only [Match3, g.table, pattern] at e <;>
    obtain ⟨a, b, c⟩ := e
  · refine ⟨Or.inl ?_, ?_⟩ <;> unfold radial axial <;> field_simp <;> simp only [a, b, c] <;> ring
  · refine ⟨Or.inr ?_, ?_⟩ <;> unfold radial axial <;> field_simp <;> simp only [a, b, c] <;> ring

/-- Arithmetic criterion for all conductance values on an even grid. -/
theorem even_spectrum (he : (m + 2) % 2 = 0) (g : Green f) {P : ℕ → Prop} {c : ℝ}
    (q : Palette P ((m : ℝ) + 2))
    (a : ∀ s, Marked P ((m : ℝ) + 2) c (radial f s) (axial f s)) : Claim m := by
  apply (even_reduction he).mpr
  intro r s u t hr ht h
  cases r with
  | south => exact hr rfl
  | north => exact q.along (a s) (a u) (g.along ht h).1 (g.along ht h).2
  | west => exact q.across (a s) (a u) (g.across (.inl rfl) h)
  | east => exact q.across (a s) (a u) (g.across (.inr rfl) h)

end Fault.Grid

/- Two independent arithmetic assertions suffice for the given even triple. -/
namespace Fault.Grid

open Arithmetic

variable {m d : ℕ} {f : Field m (m + 1)} {P : ℕ → Prop}

theorem wired_coordinates (f : Field m (m + 1)) (s : Site m) :
    wired f 1 1 (s.i.val + 1) s.j.val / wired f 1 (-1) (s.i.val + 1) s.j.val = radial f s ∧
    wired f (-1) (-1) (s.i.val + 1) s.j.val / wired f 1 (-1) (s.i.val + 1) s.j.val = axial f s := by
  simp only [wired_fin, blend_h, blend_v, blend_t, radial, axial, X, Y, Z,
      div_div_div_cancel_right₀ (show (2 : ℝ) ≠ 0 by norm_num)]
  exact ⟨trivial, trivial⟩

theorem even_certified (g : Green f) (h : m + 2 = 2 * d) (q : Palette P (2 * (d : ℝ)))
    (a : Classified d (wired f 1 1) (wired f (-1) (-1)) (wired f 1 (-1)))
    (b : Spectrum P d (wired f 1 1) (wired f (-1) (-1)) (wired f 1 (-1))) :
    Claim m := by
  have hn : (m : ℝ) + 2 = 2 * (d : ℝ) := by exact_mod_cast h
  let c := wired f 1 1 1 0 / wired f 1 (-1) 1 0
  apply even_spectrum (c := c) (P := P) (by omega) g (hn.symm ▸ q)
  have half (s : Site m) (v : s.i.val + 1 ≤ d) :
      Marked P (2 * (d : ℝ)) c (radial f s) (axial f s) := by
    have k := s.upper
    rw [Fin.lt_def, Fin.val_rev] at k
    rw [← (wired_coordinates f s).1, ← (wired_coordinates f s).2]
    exact a.combine b (by omega) v (by omega)
  intro s
  rw [hn]
  by_cases v : s.i.val + 1 ≤ d
  · exact half s v
  let u : Site m := ⟨s.i.rev, s.j, s.upper⟩
  have vv : u.i.val + 1 ≤ d := by
    change s.i.rev.val + 1 ≤ d
    rw [Fin.val_rev]
    omega
  have er : radial f u = radial f s := by
    simp only [radial, X, Y, Z, u, bottom_rev, Fin.rev_rev]
    ring
  have ea : axial f u = -axial f s := by
    simp only [axial, X, Y, u, Fin.rev_rev]
    ring
  have z := (half u vv).flip
  rwa [er, ea, neg_neg] at z

end Fault.Grid
