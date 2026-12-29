import GridFault.Counting
import GridFault.Families.Scan
import GridFault.Local.Filter

/-!
# The nineteen remaining folded positions

On the specified multiples of 128, each surviving comparison has one
site on a marked row and the other above one of the positions in `holes19`.
The condition `residual` allows either order.
-/

noncomputable section

/- An explicit criterion for descent through the 257-adic filter. -/
namespace Fault.Lattice.Mask
open Arithmetic Deep

variable {u : ℕ}

/-- The coprimality conditions and the five power checks imply descent to side 128. -/
theorem screened (h : Nat.Coprime (2 * 43 * 257) u)
    (r : ∀ (K : Type) [Field K] [CharP K 257] [Fact (Nat.Prime 257)], Checks K) :
    Bridge 128 257 u := by
  letI : Fact (Nat.Prime 257) := ⟨prime257⟩
  rw [Nat.coprime_mul_iff_left, Nat.coprime_mul_iff_left] at h
  have q := Nat.prime_two.coprime_iff_not_dvd.mp h.1.1
  have o : Odd u := Nat.odd_iff.mpr (by omega)
  exact by_block (N := 128) (block128 (r (AlgebraicClosure (ZMod 257))) o h.1.2)
    (by decide) (by decide) (by decide) o h.2

end Fault.Lattice.Mask

/- Explicit 257-adic reduction of the physical fixed-measurement claim. -/
namespace Fault.Lattice.Mask
open Deep

theorem certified (K : Type) [Field K] [CharP K 257] [Fact (Nat.Prime 257)] : Checks K :=
  ⟨fun _ => factor div_check mul_check, fun _ => val2, fun _ => val3,
   fun _ => val4, fun _ => val5, fun _ => val6⟩

theorem explicit_bridge {u : ℕ} (h : Nat.Coprime (2 * 43 * 257) u) : Bridge 128 257 u :=
  screened h certified

end Fault.Lattice.Mask

namespace Fault.Grid
open Lattice Lattice.Base Lattice.Base.N128 Lattice.Deep Lattice.Mask Region

variable {m u : ℕ}

/-- No mixed pair can produce these same three readings up to a common factor. -/
theorem grid128_only (n : m + 2 = 128 * u) (h : Nat.Coprime (2 * 43 * 257) u)
    {r : Region} {s v : Site m} {t : ℝ} (hr : r ≠ south) (ht : 0 < t)
    (e : Match3 (locate south s) (locate r v) t) : r = north ∧ leftOver u s v :=
  only_horizontal (explicit_bridge h) n (to_green exact_grid) exact_mask hr ht e

end Fault.Grid

/- Removing the seam and two of the twenty-one folded pairs by dyadic information. -/
namespace Fault.Grid.Sieve
open Arithmetic Lattice Lattice.Base Lattice.Base.N128 Lattice.Deep Lattice.Mask Region

variable {m d u : ℕ} {f : Grid.Field m (m + 1)} {s v : Site m} {t : ℝ}

def holes19 : List (ℕ × ℕ) :=
  [(3, 35), (4, 51), (4, 60), (7, 7), (8, 7), (12, 26), (13, 49), (20, 62), (27, 1), (27, 58),
   (28, 16), (28, 43), (31, 40), (40, 36), (45, 34), (45, 59), (47, 52), (50, 8), (57, 25)]

def gap19 (s : Site m) :=
    Deep.folded ((s.i.val + 1) % 128) (s.j.val % 128) ∈ holes19

def residual (u : ℕ) (s v : Site m) :=
    (markedRow (64 * u) s ∧ gap19 v) ∨ (gap19 s ∧ markedRow (64 * u) v)

theorem hole_types {z : ℕ × ℕ} (e : z ∈ holes) (w : z ∉ holes19) :
    z = (1, 0) ∨ z = (32, 63) := by
  simp only [holes, holes19, List.mem_cons, List.not_mem_nil, or_false] at *
  tauto

theorem miss (n : m + 2 = 128 * u) (o : Odd u) (a : unlit s) (e : ¬gap19 s) :
    Miss (64 * u) (shortCut s) s.j.val := by
  obtain ⟨k, hk⟩ := o
  have cut : (s.i.val + 1) % 128 = 0 ∨
      (s.i.val + 1) % 128 = 32 ∨ (s.i.val + 1) % 128 = 96 ∨
      (((s.i.val + 1) % 128 = 1 ∨ (s.i.val + 1) % 128 = 127) ∧
        (s.j.val % 128 = 0 ∨ s.j.val % 128 = 127)) := by
    rcases a with h|h
    · exact .inl h
    have w := hole_types h e
    simp only [Deep.folded, Prod.mk.injEq] at w
    omega
  unfold Miss shortCut
  rw [Fin.val_rev]
  omega

theorem at_miss (a : Green f) (h : m + 2 = 2 * d) (hd : 16 ∣ d)
    (p : Miss d (shortCut s) s.j.val) :
    Marked (fun r => r = 257) (2 * d) (originRatio f) (radial f s) (axial f s) := by
  have y := s.upper
  rw [Fin.lt_def, Fin.val_rev] at y
  have j : s.j.val < d := by omega
  have l : 1 ≤ shortCut s := by unfold shortCut; omega
  have z := a.quarter h (by omega)
  have q := Q2.classified _ _ _ _ hd (by omega) z _ l p.1.le _ j
  have b : shortCut s % 4 ≠ 2 := by have := p.2.2; omega
  have w := q.mark (P := fun r => r = 257) (fun e => (e p).elim) (fun t => (b t).elim)
  rcases min_choice (s.i.val + 1) (s.i.rev.val + 1) with r|r
  · change shortCut s = s.i.val + 1 at r
    rw [r, (wired_coordinates f s).1, (wired_coordinates f s).2] at w
    exact w
  change shortCut s = s.i.rev.val + 1 at r
  let v : Site m := ⟨s.i.rev, s.j, s.upper⟩
  have er : radial f v = radial f s := by
    simp only [radial, X, Y, Z, v, bottom_rev, Fin.rev_rev]; ring
  have ea : axial f v = -axial f s := by
    simp only [axial, X, Y, v, Fin.rev_rev]; ring
  change shortCut s = v.i.val + 1 at r
  change Miss d (shortCut s) v.j.val at p
  have z' := w.flip
  rw [r, ← show v.j.val = s.j.val from rfl, (wired_coordinates f v).1, (wired_coordinates f v).2,
     er, ea, neg_neg] at z'
  exact z'

end Fault.Grid.Sieve

/- The dyadic data eliminate two folded pairs and the entire zero cut. -/
namespace Fault.Grid.Sieve
open Arithmetic Lattice Lattice.Base Lattice.Base.N128 Lattice.Deep Lattice.Mask Region

variable {m u : ℕ} {f : Grid.Field m (m + 1)} {s v : Site m} {t : ℝ}

theorem free (q : Bridge 128 257 u) (n : m + 2 = 128 * u) (a : Green f)
    (b : markedRow (64 * u) s) :
    Marked (fun p => p = 257) (2 * (↑(64 * u : ℕ) : ℝ)) (originRatio f) (radial f s) (axial f s) := by
  have l := (lit_or_gap q n a (to_green exact_grid) exact_mask s).resolve_right (fun x => x.2 b)
  rcases row_alternatives (d := 64 * u) a (by omega) (by omega) s with w|w
  · exact .inl ⟨w, .inl ⟨_, rfl, l⟩⟩
  exact .inr ⟨w.2, by rintro _ rfl; exact l⟩

theorem narrow (q : Bridge 128 257 u) (n : m + 2 = 128 * u)
    (ht : 0 < t) (e : Match3 (locate south s) (locate north v) t) : residual u s v := by
  obtain ⟨f, a⟩ := green_exists m
  have p : Palette (fun r => r = 257) (2 * (↑(64 * u : ℕ) : ℝ)) := by
    have := q.odd.pos
    refine ⟨by positivity, ⟨(↑(64 * u : ℕ) : ℝ), Regular.nat .., by simp⟩, ⟨_, rfl⟩, ?_⟩
    rintro _ rfl
    decide
  obtain ⟨x, y⟩ := a.along ht e
  have r : m + 2 = 2 * (64 * u) := by omega
  rcases (only_horizontal q n (to_green exact_grid) exact_mask (by decide) ht e).2 with ⟨h, w⟩|⟨w, h⟩
  · refine .inl ⟨h, ?_⟩
    by_contra l
    exact p.along (free q n a h) (at_miss a r (by omega) (miss n q.odd w l)) x y
  refine .inr ⟨?_, h⟩
  by_contra l
  exact p.along (at_miss a r (by omega) (miss n q.odd w l)) (free q n a h) x y

theorem reduction19 (n : m + 2 = 128 * u) (h : Nat.Coprime (2 * 43 * 257) u) :
    Claim m ↔ ∀ (s v : Site m) (t : ℝ), residual u s v → 0 < t →
      ¬ Match3 (locate south s) (locate north v) t := by
  rw [even_reduction (by omega)]
  refine ⟨fun c s v t _ => c north s v t (by decide), ?_⟩
  intro c r s v t hr ht e
  obtain rfl := (grid128_only n h hr ht e).1
  exact c s v t (narrow (explicit_bridge h) n ht e) ht e

end Fault.Grid.Sieve

/- Physical consequences for the fixed measurements. Every competing explanation includes its severity. -/
namespace Fault.Grid.Sieve
open Region Risk Lattice.Mask

variable {m u : ℕ} {e f g : Edge m} {c b a : ℝ} {y : Fin 3 → ℝ}

theorem oriented (n : m + 2 = 128 * u) (h : Nat.Coprime (2 * 43 * 257) u)
    (x : agrees e f) (ne : e ≠ f) :
    ∃ s v : Site m, residual u s v ∧
      ((e = locate south s ∧ f = locate north v) ∨ (e = locate north v ∧ f = locate south s)) := by
  obtain ⟨r, s, rfl⟩ := every_region (even_off (by omega) e)
  obtain ⟨z, v, rfl⟩ := every_region (even_off (by omega) f)
  have p := opposite x ne
  by_cases q : r = south
  · subst r
    obtain ⟨t, ht, w⟩ := x
    obtain rfl := (grid128_only n h (p.mp rfl) ht w).1
    exact ⟨s, v, narrow (explicit_bridge h) n ht w, .inl ⟨rfl, rfl⟩⟩
  have g : z = south := by tauto
  subst z
  obtain ⟨t, ht, w⟩ := Risk.flip x
  obtain rfl := (grid128_only n h q ht w).1
  exact ⟨v, s, narrow (explicit_bridge h) n ht w, .inr ⟨rfl, rfl⟩⟩

/-- A necessary condition on the actual physical location of either fault. -/
theorem necessary (n : m + 2 = 128 * u) (h : Nat.Coprime (2 * 43 * 257) u) (x : ambiguous e) :
    ∃ s : Site m, (markedRow (64 * u) s ∨ gap19 s) ∧ (e = locate north s ∨ e = locate south s) := by
  obtain ⟨f, c, b, y, hc, hb, w, z, ne⟩ := x
  obtain ⟨t, ht, same, _, v⟩ := shared_record hc hb w z
  rw [if_neg (show ¬m % 2 = 1 by omega)] at v
  obtain ⟨s, l, r, j⟩ := oriented n h (e := e) (f := f) ⟨t, ht, v⟩ (fun q => ne ⟨q, same q⟩)
  rcases j with ⟨a, _⟩|⟨a, _⟩
  · exact ⟨s, r.elim (fun x => .inl x.1) (fun x => .inr x.1), .inr a⟩
  exact ⟨l, r.elim (fun x => .inr x.2) (fun x => .inl x.2), .inl a⟩

/-- Every vertical wire and its real conductance are uniquely identifiable, even
if a proposed second fault is allowed to be horizontal. -/
theorem vertical (n : m + 2 = 128 * u) (h : Nat.Coprime (2 * 43 * 257) u)
    (z : Slot m) (hc : Valid c) (hb : Valid b)
    (r : Observes (link m) (tests m) (.inr z) c y)
    (w : Observes (link m) (tests m) f b y) :
    .inr z = f ∧ c = b := by
  by_contra l
  obtain ⟨s, _, t⟩ := necessary n h (e := .inr z) ⟨f, c, b, y, hc, hb, r, w, l⟩
  simp [locate] at t

end Fault.Grid.Sieve
