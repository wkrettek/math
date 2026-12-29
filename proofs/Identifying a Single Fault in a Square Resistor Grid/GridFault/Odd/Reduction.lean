import GridFault.Finite.Range
import GridFault.Odd.Track

/-!
# The five comparisons left on odd grids

The conclusion `odd_reduced` is an equivalence. Its predicate `Remaining`
lists all surviving region pairs. The west–east case also needs `Track`,
which fixes the left wire and restricts the right wire.
-/

noncomputable section

/- Exclude two distinct east wires and any rival for a wire incident to A. -/
namespace Fault.Grid

open Region
variable {m : ℕ} {s u : Site m} {r q : Region} {t : ℝ}

theorem east_unique (ho : m % 2 = 1) (ht : 0 < t)
    (h : MatchShift (locate east s) (locate east u) t) :
    locate east s = locate east u := by
  rcases lt_or_ge (m + 2) 51 with a|a
  · exact (odd_reduction (by omega : (m + 2) % 2 ≠ 0)).mp
      (through150 (by omega)) _ _ t (locate_off ..) (locate_off ..) ht h
  have p : Half m (m / 2) := ⟨by omega, by omega⟩
  obtain ⟨g, hg⟩ := green_exists m
  exact congrArg (locate east)
    (hg.east_inject p.axis (Square.boundary_large hg.dirichlet ho a) ht h)

def AtA (r : Region) (s : Site m) := (r = north ∨ r = west) ∧ s = home m

theorem corner_unique (ho : m % 2 = 1) (ht : 0 < t) (a : AtA r s)
    (h : MatchShift (locate r s) (locate q u) t) : locate r s = locate q u := by
  rcases lt_or_ge (m + 2) 51 with l|l
  · exact (odd_reduction (by omega : (m + 2) % 2 ≠ 0)).mp
      (through150 (by omega)) _ _ t (locate_off ..) (locate_off ..) ht h
  have p : Half m (m / 2) := ⟨by omega, by omega⟩
  obtain ⟨g, hg⟩ := green_exists m
  obtain ⟨d, rfl⟩ := a
  obtain ⟨rfl, rfl⟩ := hg.home_match p (Square.boundary_large hg.dirichlet ho l) d ht h
  rfl

inductive OpenPair : Region → Region → Prop where
  | nn : OpenPair north north
  | ns : OpenPair north south
  | ne : OpenPair north east
  | sw : OpenPair south west
  | se : OpenPair south east
  | we : OpenPair west east

theorem odd_remaining (ho : m % 2 = 1) :
    Claim m ↔ ∀ (r q : Region) (s u : Site m) (t : ℝ), OpenPair r q →
      ¬ AtA r s → ¬ AtA q u → 0 < t →
      MatchShift (locate r s) (locate q u) t → locate r s = locate q u := by
  constructor
  · intro c _ _ _ _ v _ _ _
    exact (odd_reduction (by omega : (m + 2) % 2 ≠ 0)).mp c _ _ v (locate_off ..) (locate_off ..)
  intro c
  rcases lt_or_ge (m + 2) 51 with l|l
  · exact through150 (by omega)
  have p : Half m (m / 2) := ⟨by omega, by omega⟩
  apply (odd_sector_reduction p).mpr
  intro x y f g v a hv z
  by_cases b : AtA x f
  · exact corner_unique ho hv b z
  by_cases d : AtA y g
  · exact (corner_unique ho (inv_pos.mpr hv) d (z.reverse hv)).symm
  rcases a with _|_|_|_|_|_|_
  · exact c _ _ _ _ _ .nn b d hv z
  · exact c _ _ _ _ _ .ns b d hv z
  · exact c _ _ _ _ _ .ne b d hv z
  · exact c _ _ _ _ _ .sw b d hv z
  · exact c _ _ _ _ _ .se b d hv z
  · exact c _ _ _ _ _ .we b d hv z
  · exact east_unique ho hv z

end Fault.Grid

namespace Fault.Grid
open Region

variable {m : ℕ} {e f : Edge m} {s u : Site m} {c d t : ℝ}

theorem vertical_map (i : Row m) (j : Axis m) (a : offAxis (m := m) (.inr (i, j))) :
    ∃ (r : Region) (s : Site m), (r = west ∨ r = east) ∧ (Sum.inr (i, j) : Edge m) = locate r s := by
  obtain ⟨r, s, e⟩ := every_region a
  refine ⟨r, s, ?_, e⟩
  cases r <;> simp_all [locate]

def Track (s u : Site m) :=
  s.i.val = 0 ∧ s.j.val = ((m + 2) / 2) % 2 + 4 ∧ (u.i.val + 1) % 2 = 1 ∧ u.j.rev.val % 8 = s.j.val ∧
       u.i.val + 2 < u.j.val

def OrderedPair (e f : Edge m) := ∃ s u : Site m, e = locate west s ∧ f = locate east u ∧ Track s u

theorem shift_large (ho : m % 2 = 1) (hn : 150 ≤ m + 2)
    (ht : 0 < t) (h : MatchShift (locate west s) (locate east u) t) :
    Track s u ∧ ∀ c d, Valid c →
      meter (locate west s) c (sides m west) = meter (locate east u) d (sides m west) → c ≠ d := by
  have p : s ≠ home m := by
    intro a
    have z := locate_region _ _ _ _ (corner_unique ho ht ⟨.inr rfl, a⟩ h)
    contradiction
  refine ⟨vertical_index ho hn ht p h, ?_⟩
  rintro c _ hc eq rfl
  exact known_vertical_large ho hn ht p h hc eq

end Fault.Grid

/- The only possible ambiguity between two vertical edges has a prescribed left endpoint and strictly
different conductances. -/
namespace Fault.Grid
open Region

variable {m : ℕ} {e f : Edge m} {s u : Site m} {c d t : ℝ}

variable {i j : Slot m}

theorem vertical_large {y : Fin 3 → ℝ} (hn : 150 ≤ m + 2) (hc : Valid c) (hd : Valid d)
    (a : Observes (link m) (tests m) (.inr i) c y)
    (b : Observes (link m) (tests m) (.inr j) d y) :
    (i = j ∧ c = d) ∨ m % 2 = 1 ∧ c ≠ d ∧
      (OrderedPair (m := m) (.inr i) (.inr j) ∨ OrderedPair (.inr j) (.inr i)) := by
  obtain ⟨t, ht, eq, w, r⟩ := shared_record hc hd a b
  rcases i with ⟨i, l⟩
  rcases j with ⟨j, k⟩
  by_cases same : (Sum.inr (i, l) : Edge m) = .inr (j, k)
  · exact .inl ⟨Sum.inr.inj same, eq same⟩
  have h1 : offAxis (m := m) (.inr (i, l)) ∧ offAxis (m := m) (.inr (j, k)) := by
    split at r
    · exact ⟨of_not_not fun x => same (axis_unique ht r x),
        of_not_not fun x => same (axis_unique (inv_pos.mpr ht) (r.reverse ht) x).symm⟩
    exact ⟨even_off (by omega) _, even_off (by omega) _⟩
  right
  obtain ⟨u, s, g, x⟩ := vertical_map i l h1.1
  obtain ⟨v, p, f, z⟩ := vertical_map j k h1.2
  rw [x, z] at r same w ⊢
  split at r
  next ho =>
    refine ⟨ho, ?_⟩
    have l' : Half m (m / 2) := ⟨by omega, by omega⟩
    rcases g with rfl|rfl <;> rcases f with rfl|rfl
    · exact (same (congrArg (locate west) (west_unique l' ht r))).elim
    · obtain ⟨q, y⟩ := shift_large ho hn ht r
      exact ⟨y _ _ hc w, .inl ⟨_, _, rfl, rfl, q⟩⟩
    · obtain ⟨q, y⟩ := shift_large ho hn (inv_pos.mpr ht) (r.reverse ht)
      exact ⟨(y _ _ hd w.symm).symm, .inr ⟨_, _, rfl, rfl, q⟩⟩
    exact (same (east_unique ho ht r)).elim
  rcases region_pair ht r with ⟨rfl, rfl⟩|⟨_, d⟩
  · contradiction
  rcases g with rfl|rfl <;> rcases f with rfl|rfl <;> simp at d

/- Identification from the three prescribed readings with vertical faults and the residual odd cases. -/

theorem vertical_all {y : Fin 3 → ℝ} (hc : Valid c) (hd : Valid d)
    (a : Observes (link m) (tests m) (.inr i) c y)
    (b : Observes (link m) (tests m) (.inr j) d y) :
    (i = j ∧ c = d) ∨ m % 2 = 1 ∧ c ≠ d ∧
      (OrderedPair (m := m) (.inr i) (.inr j) ∨ OrderedPair (.inr j) (.inr i)) := by
  rcases lt_or_ge (m + 2) 150 with hn|hn
  · obtain ⟨eq, rfl⟩ := through150 hn.le _ _ _ _ _ hc hd a b
    exact .inl ⟨Sum.inr.inj eq, rfl⟩
  exact vertical_large hn hc hd a b

/-- At any given fault conductance, including a break, the three fixed readings
identify every vertical edge among all vertical edges on every grid. -/
theorem vertical_known {y : Fin 3 → ℝ} (hc : Valid c)
    (a : Observes (link m) (tests m) (.inr i) c y)
    (b : Observes (link m) (tests m) (.inr j) c y) : i = j := by
  rcases vertical_all hc hc a b with w|⟨_, w, _⟩
  · exact w.1
  exact (w rfl).elim

theorem horizontal_cross (ho : m % 2 = 1) (ht : 0 < t) :
    ¬ MatchShift (locate north s) (locate south u) t := by
  rcases lt_or_ge (m + 2) 150 with hn|hn
  · intro h
    have eq := (odd_reduction (by omega : (m + 2) % 2 ≠ 0)).mp (through150 hn.le)
      _ _ t (locate_off ..) (locate_off ..) ht h
    have z := locate_region _ _ _ _ eq
    contradiction
  exact Square.Beam.no_horizontal_cross ho hn s u ht

theorem vertical_track (ho : m % 2 = 1) (ht : 0 < t)
    (h : MatchShift (locate west s) (locate east u) t) : Track s u := by
  rcases lt_or_ge (m + 2) 150 with hn|hn
  · have eq := (odd_reduction (by omega : (m + 2) % 2 ≠ 0)).mp (through150 hn.le)
      _ _ t (locate_off ..) (locate_off ..) ht h
    have z := locate_region _ _ _ _ eq
    contradiction
  exact (shift_large ho hn ht h).1

theorem track_unique {s' u' : Site m} {v : ℝ} (ho : m % 2 = 1) (ht : 0 < t) (hv : 0 < v)
    (h : MatchShift (locate west s) (locate east u) t)
    (k : MatchShift (locate west s') (locate east u') v) :
    s = s' ∧ locate east u = locate east u' := by
  obtain ⟨a, b, _⟩ := vertical_track ho ht h
  obtain ⟨p, q, _⟩ := vertical_track ho hv k
  have e : s = s' := by
    have r : s.i = s'.i := Fin.ext (a.trans p.symm)
    have z : s.j = s'.j := Fin.ext (b.trans q.symm)
    cases s
    cases s'
    simp_all only [Site.mk.injEq, and_self]
  subst s'
  refine ⟨rfl, east_unique ho (mul_pos (inv_pos.mpr ht) hv) ?_⟩
  obtain ⟨a, b, c⟩ := h.reverse ht
  obtain ⟨x, y, z⟩ := k
  simp only [MatchShift, a, b, c, x, y, z, mul_assoc, and_self]

inductive Remaining : Region → Region → Site m → Site m → Prop where
  | nn {s u : Site m} : Remaining north north s u
  | ne {s u : Site m} : Remaining north east s u
  | sw {s u : Site m} : Remaining south west s u
  | se {s u : Site m} : Remaining south east s u
  | we {s u : Site m} : Track s u → Remaining west east s u

/-- Exact residual problem for odd side lengths. -/
theorem odd_reduced (ho : m % 2 = 1) :
    Claim m ↔ ∀ (r q : Region) (s u : Site m) (t : ℝ), Remaining r q s u →
      ¬ AtA r s → ¬ AtA q u → 0 < t →
      MatchShift (locate r s) (locate q u) t → locate r s = locate q u := by
  constructor
  · intro c _ _ _ _ v _ _ _
    exact (odd_reduction (by omega : (m + 2) % 2 ≠ 0)).mp c _ _ v (locate_off ..) (locate_off ..)
  intro c
  apply (odd_remaining ho).mpr
  intro r q s u t op a b ht h
  cases op
  · exact c _ _ _ _ _ .nn a b ht h
  · exact (horizontal_cross ho ht h).elim
  · exact c _ _ _ _ _ .ne a b ht h
  · exact c _ _ _ _ _ .sw a b ht h
  · exact c _ _ _ _ _ .se a b ht h
  exact c _ _ _ _ _ (.we (vertical_track ho ht h)) a b ht h

end Fault.Grid
