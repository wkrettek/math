import GridFault.Odd.Reduction

/-!
# Counting wires compatible with an alternative explanation

A wire is ambiguous if some admissible conductance on it shares a
record with another fault. The bounds are deterministic counts of such
wires. They require no distribution of conductance values.
-/

noncomputable section

/- Assign an ambiguous edge and its partner to a lower horizontal edge on even grids. -/
namespace Fault.Grid.Risk
open Region
variable {m : ℕ} {s u : Site m} {e f g : Edge m} {t : ℝ}

def explains (b : Bool) (e g : Edge m) :=
  if b then e = g else e ≠ g ∧ agrees e g

open scoped Classical

/-- At some severity this location shares its three readings with a different fault. -/
def ambiguous (e : Edge m) :=
  ∃ (f : Edge m) (c b : ℝ) (y : Fin 3 → ℝ),
    Valid c ∧ Valid b ∧ Observes (link m) (tests m) e c y ∧
    Observes (link m) (tests m) f b y ∧ ¬(e = f ∧ c = b)

def rows (m : ℕ) := (m + 2) / 2

theorem under_row (s : Site m) : s.j.val < rows m := by
  have h := s.upper
  rw [Fin.lt_def, Fin.val_rev] at h
  unfold rows
  omega

theorem same_site (x : s.i.val = u.i.val) (y : s.j.val = u.j.val) : s = u := by
  have a : s.i = u.i := Fin.ext x
  have b : s.j = u.j := Fin.ext y
  cases s; cases u
  simp_all only [Site.mk.injEq, and_self]

/-- Give a unique code to one wire of each possible pair on an even grid.
One more bit selects that wire or its unique partner. -/
theorem count_codes {α : Type} [Fintype α] (ev : (m + 2) % 2 = 0)
    (pick : α → Region) (tag : α → Site m → Prop)
    (one : ∀ {k s u}, tag k s → tag k u → s = u)
    (hit : ∀ {r s u t}, r ≠ south → 0 < t → Match3 (locate south s) (locate r u) t →
      (∃ k, pick k = south ∧ tag k s) ∨ (∃ k, pick k = r ∧ tag k u)) :
    Fintype.card {e : Edge m // ambiguous e} ≤ 2 * Fintype.card α := by
  let owns (k : α × Bool) (e : Edge m) :=
    ∃ s, tag k.1 s ∧ explains k.2 e (locate (pick k.1) s)
  have get (e : {e : Edge m // ambiguous e}) : ∃ k, owns k e.val := by
    obtain ⟨e, f, c, b, y, hc, hb, x, w, ne⟩ := e
    obtain ⟨t, ht, same, _, v⟩ := shared_record hc hb x w
    rw [if_neg (show ¬m % 2 = 1 by omega)] at v
    have n : e ≠ f := fun q => ne ⟨q, same q⟩
    obtain ⟨r, s, rfl⟩ := every_region (even_off ev e)
    obtain ⟨z, u, rfl⟩ := every_region (even_off ev f)
    have h := opposite ⟨_, ht, v⟩ n
    have choice : (∃ k, pick k = r ∧ tag k s) ∨ (∃ k, pick k = z ∧ tag k u) := by
      by_cases q : r = south
      · subst r
        exact hit (h.mp rfl) ht v
      obtain rfl : z = south := by tauto
      obtain ⟨a, ha, g⟩ := flip ⟨_, ht, v⟩
      exact (hit q ha g).symm
    rcases choice with ⟨k, rfl, p⟩ | ⟨k, rfl, p⟩
    · exact ⟨(k, true), s, p, rfl⟩
    exact ⟨(k, false), u, p, n, _, ht, v⟩
  choose label record using get
  have inj : Function.Injective label := by
    intro x y eq
    apply Subtype.ext
    obtain ⟨s, a, p⟩ := record x
    rw [eq] at a p
    obtain ⟨u, b, q⟩ := record y
    obtain rfl := one a b
    unfold explains at p q
    split at p
    next h => rw [if_pos h] at q; exact p.trans q.symm
    next h =>
      rw [if_neg h] at q
      exact unique_partner ev p.2 q.2 p.1 q.1
  simpa only [Fintype.card_prod, Fintype.card_bool, mul_comm] using Fintype.card_le_of_injective label inj

/-- On an even square, at most half the wires can have a competing explanation. -/
theorem half (ev : (m + 2) % 2 = 0) :
    2 * Fintype.card {e : Edge m // ambiguous e} ≤ Fintype.card (Edge m) := by
  let tag (k : Row m × Fin (rows m)) (s : Site m) := s.i = k.1 ∧ s.j.val = k.2.val
  have one {k s u} (a : tag k s) (b : tag k u) : s = u :=
    same_site (congrArg Fin.val (a.1.trans b.1.symm)) (a.2.trans b.2.symm)
  have h := count_codes ev (fun _ => south) tag one
    (fun {_ s _ _} _ _ _ => .inl ⟨(s.i, ⟨_, under_row s⟩), rfl, rfl, rfl⟩)
  have a : 2 * rows m = m + 2 := by unfold rows; omega
  simp only [Edge, Slot, Axis, Row, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin] at h ⊢
  nlinarith [congrArg (fun x => (m + 1) * x) a]

/- Counting the possible partners of left verticals in odd order. -/
open Square.Beam
def cut (m : ℕ) := (m + 4) / 3 - 1
def row (m : ℕ) := 7 * (m + 2) / 20
theorem outside_low {g : Field m (m + 1)} (hg : Green g) (hn : 150 ≤ m + 2)
    (b : ¬ (u.i.val < cut m ∨ u.j.val < row m)) : X g u < Z g u := by
  push_neg at b
  have i : Grid.next (firstCut m) ≤ u.i := by
    have v := b.1
    unfold cut at v
    unfold firstCut splitAt
    rw [ix_next (by omega), Fin.le_def, ix_val (by omega)]
    omega
  have j : outerRow m ≤ u.j := by
    have v := b.2
    unfold row at v
    unfold outerRow Rim.cap
    rw [Fin.le_def, ix_val (by omega)]
    exact v
  have l : coord g u.i u.j ≤ coord g (Grid.next (firstCut m)) u.j := by
    rcases i.eq_or_lt with e|e
    · rw [e]
    exact (hg.coord_x e u.upper).le
  have z : coord g (Grid.next (firstCut m)) u.j ≤ coord g (Grid.next (firstCut m)) (outerRow m) := by
    rcases j.eq_or_lt with e|e
    · rw [e]
    exact (hg.coord_y _ e u.upper).le
  have q := (outer_ratios hg hn).1
  unfold Rim.threshold at q
  change side g u.i u.j < bottom g u.i u.j
  rw [← div_lt_one (hg.bottom_pos ..)]
  change coord g u.i u.j < 1
  linarith only [z, l, q]

/-- In one-based cuts this is `3i < n` or `j < ⌊7n/20⌋`. -/
def inWindow (s : Site m) := s.i.val < cut m ∨ s.j.val < row m

theorem west_south (hn : 150 ≤ m + 2) (ht : 0 < t)
    (h : MatchShift (locate west s) (locate south u) t) : inWindow u := by
  by_contra b
  obtain ⟨g, hg⟩ := green_exists m
  have p : 0 < Y g s := hg.side_pos _ s.upper
  have q : 0 < Z g s := hg.bottom_pos ..
  have z := mul_lt_mul_of_pos_left (outside_low hg hn b) ht
  simp only [MatchShift, hg.table, pattern] at h
  linarith only [p, q, z, h.1, h.2.1]

theorem east_north (hn : 150 ≤ m + 2) (ht : 0 < t)
    (h : MatchShift (locate east s) (locate north u) t) : inWindow s := by
  by_contra b
  obtain ⟨g, hg⟩ := green_exists m
  have p : 0 < Y g u := hg.side_pos _ u.upper
  have q : 0 < Z g u := hg.bottom_pos ..
  have le := outside_low hg hn b
  simp only [MatchShift, hg.table, pattern] at h
  linarith only [le, h.1, h.2.1, mul_pos ht p, mul_pos ht q]

theorem east_south (hn : 150 ≤ m + 2) (ht : 0 < t)
    (h : MatchShift (locate east s) (locate south u) t) : inWindow s ∨ inWindow u := by
  by_cases low : inWindow s
  · exact Or.inl low
  right
  by_contra b
  obtain ⟨g, hg⟩ := green_exists m
  have le := outside_low hg hn low
  have z := mul_lt_mul_of_pos_left (outside_low hg hn b) ht
  simp only [MatchShift, hg.table, pattern] at h
  linarith only [le, h.1, h.2.1, z]

def relates (e f : Edge m) := ∃ t, 0 < t ∧ MatchShift e f t

abbrev SmallTag (m : ℕ) :=
  (Fin (cut m) × Fin (rows m)) ⊕ (Fin (m + 1 - cut m) × Fin (row m))

def pointOf : SmallTag m → ℕ × ℕ
  | .inl (i, j) => (i.val, j.val)
  | .inr (i, j) => (cut m + i.val, j.val)

theorem fits (h : s.i.val < cut m ∨ s.j.val < row m) :
    ∃ k : SmallTag m, pointOf k = (s.i.val, s.j.val) := by
  by_cases e : s.i.val < cut m
  · exact ⟨.inl (⟨_, e⟩, ⟨_, under_row s⟩), rfl⟩
  refine ⟨.inr (⟨s.i.val - cut m, by omega⟩, ⟨_, h.resolve_left e⟩), ?_⟩
  exact Prod.ext (Nat.add_sub_of_le (le_of_not_gt e)) rfl

theorem join_ray (x : relates e g) (y : relates f g) : relates e f := by
  obtain ⟨t, ht, a, b, c⟩ := x
  obtain ⟨w, hw, p⟩ := y
  obtain ⟨r, v, q⟩ := p.reverse hw
  exact ⟨_, mul_pos ht (inv_pos.mpr hw), by
    simp only [MatchShift, a, b, c, r, v, q, mul_assoc, and_self]⟩

abbrev PairTag (m : ℕ) := (Fin 2 × Row m × Fin (rows m)) ⊕
  (Fin 1 ⊕ Fin 1) ⊕ SmallTag m ⊕ SmallTag m

def vsite (e : Edge m) := ∃ s : Site m, e = locate west s ∨ e = locate east s

def mark (e : Edge m) : PairTag m → Prop
  | .inl k => ∃ s : Site m, s.i = k.2.1 ∧ s.j.val = k.2.2.val ∧
      e = locate (if k.1 = 0 then north else south) s
  | .inr (.inl (.inl _)) => ∃ s u : Site m, e = locate west s ∧ relates e (locate east u)
  | .inr (.inl (.inr _)) => ∃ s u : Site m, e = locate east s ∧ relates (locate west u) e
  | .inr (.inr (.inl k)) => ∃ s : Site m, e = locate east s ∧ pointOf k = (s.i.val, s.j.val)
  | .inr (.inr (.inr k)) => ∃ u : Site m, relates e (locate south u) ∧
      pointOf k = (u.i.val, u.j.val) ∧ vsite e ∧ ∀ f, vsite f → relates e f → e = f

theorem mark_inj (ho : m % 2 = 1) {k : PairTag m} (x : mark e k) (y : mark f k) : e = f := by
  rcases k with k|((_|_)|(k|k)) <;> simp only [mark] at x y
  · obtain ⟨s, a, b, rfl⟩ := x
    obtain ⟨u, p, q, rfl⟩ := y
    rw [same_site (congrArg Fin.val (a.trans p.symm)) (b.trans q.symm)]
  · obtain ⟨s, v, rfl, t, ht, h⟩ := x
    obtain ⟨u, w, rfl, z, hz, p⟩ := y
    rw [(track_unique ho ht hz h p).1]
  · obtain ⟨s, v, rfl, t, ht, h⟩ := x
    obtain ⟨u, w, rfl, z, hz, p⟩ := y
    exact (track_unique ho ht hz h p).2
  · obtain ⟨s, rfl, a⟩ := x
    obtain ⟨u, rfl, b⟩ := y
    have z := Prod.mk.inj (a.symm.trans b)
    rw [same_site z.1 z.2]
  obtain ⟨s, h, a, _, p⟩ := x
  obtain ⟨u, i, b, q, _⟩ := y
  have z := Prod.mk.inj (a.symm.trans b)
  obtain rfl := same_site z.1 z.2
  exact p f q (join_ray h i)

theorem vert_mark (ho : m % 2 = 1) (hn : 150 ≤ m + 2) (ve : vsite e) (vf : vsite f) (ne : e ≠ f)
    (v : relates e f) : ∃ k, mark e k := by
  obtain ⟨s, rfl|rfl⟩ := ve <;> obtain ⟨u, rfl|rfl⟩ := vf <;> obtain ⟨t, ht, h⟩ := v
  · have hl : Half m (m / 2) := ⟨by omega, by omega⟩
    exact (ne (congrArg (locate west) (west_unique hl ht h))).elim
  · exact ⟨.inr (.inl (.inl 0)), s, u, rfl, _, ht, h⟩
  · exact ⟨.inr (.inl (.inr 0)), s, u, rfl, _, inv_pos.mpr ht, h.reverse ht⟩
  exact (ne (east_unique ho ht h)).elim

theorem assign_both (ho : m % 2 = 1) (hn : 150 ≤ m + 2) (p : ambiguous e) :
    ∃ k, mark e k := by
  obtain ⟨f, c, b, y, hc, hb, x, w, ne⟩ := p
  obtain ⟨t, ht, same, _, v⟩ := shared_record hc hb x w
  rw [if_pos ho] at v
  have n : e ≠ f := fun q => ne ⟨q, same q⟩
  have pe : offAxis e := by
    by_contra z
    exact n (axis_unique ht v z)
  have pf : offAxis f := by
    by_contra z
    exact n (axis_unique (inv_pos.mpr ht) (v.reverse ht) z).symm
  obtain ⟨r, s, rfl⟩ := every_region pe
  by_cases ve : vsite (locate r s)
  · by_cases bad : ∃ g, vsite g ∧ locate r s ≠ g ∧ relates (locate r s) g
    · obtain ⟨g, vg, ng, b⟩ := bad
      exact vert_mark ho hn ve vg ng b
    have un : ∀ g, vsite g → relates (locate r s) g → locate r s = g := by
      intro g vg z
      by_contra ng
      exact bad ⟨g, vg, ng, z⟩
    have south_tag (u : Site m) (y : relates (locate r s) (locate south u))
        (a : inWindow u) : ∃ k, mark (locate r s) k := by
      obtain ⟨k, hk⟩ := fits a
      exact ⟨.inr (.inr (.inr k)), u, y, hk, ve, un⟩
    obtain ⟨z, u, rfl⟩ := every_region pf
    have no : ¬ vsite (locate z u) := fun q => n (un _ q ⟨_, ht, v⟩)
    obtain ⟨s', h|h⟩ := ve
    · rw [h] at v
      cases z
      · exact (nw_impossible (inv_pos.mpr ht) (v.reverse ht)).elim
      · exact south_tag u (by rw [h]; exact ⟨_, ht, v⟩) (west_south hn ht v)
      · exact (no ⟨u, .inl rfl⟩).elim
      exact (no ⟨u, .inr rfl⟩).elim
    rw [h] at v
    by_cases low : inWindow s'
    · obtain ⟨k, hk⟩ := fits low
      exact ⟨.inr (.inr (.inl k)), s', h, hk⟩
    cases z
    · exact (low (east_north hn ht v)).elim
    · exact south_tag u (by rw [h]; exact ⟨_, ht, v⟩) ((east_south hn ht v).resolve_left low)
    · exact (no ⟨u, .inl rfl⟩).elim
    exact (no ⟨u, .inr rfl⟩).elim
  cases r
  · exact ⟨.inl (0, s.i, ⟨_, under_row s⟩), s, rfl, rfl, rfl⟩
  · exact ⟨.inl (1, s.i, ⟨_, under_row s⟩), s, rfl, rfl, rfl⟩
  · exact (ve ⟨s, .inl rfl⟩).elim
  exact (ve ⟨s, .inr rfl⟩).elim

theorem both_card (ho : m % 2 = 1) (hn : 150 ≤ m + 2) :
    Fintype.card {e : Edge m // ambiguous e} ≤ Fintype.card (PairTag m) := by
  have get (e : {e : Edge m // ambiguous e}) : ∃ k, mark e.val k :=
    assign_both ho hn e.property
  choose f hf using get
  have hi : Function.Injective f := by
    intro x y eq
    apply Subtype.ext
    exact mark_inj ho (hf x) (by rw [eq]; exact hf y)
  exact Fintype.card_le_of_injective f hi

theorem pair_count (ho : m % 2 = 1) (hn : 150 ≤ m + 2) :
    10 * Fintype.card (PairTag m) < 9 * Fintype.card (Edge m) := by
  have a : 3 * cut m ≤ m + 1 := by unfold cut; omega
  have b : 20 * row m ≤ 7 * (m + 2) := by unfold row; omega
  have c : 2 * rows m = m + 1 := by unfold rows; omega
  have x : cut m + (m + 1 - cut m) = m + 1 := by omega
  have h := Nat.mul_le_mul_right (m + 1 - cut m) b
  have l := Nat.mul_le_mul_right (m + 1) a
  have y := congrArg (fun t => t * (m + 1)) x
  have z := congrArg (fun t => t * (m + 1)) c
  have u := congrArg (fun t => t * cut m) c
  simp only [PairTag, SmallTag, Edge, Slot, Axis, Row, Fintype.card_sum, Fintype.card_prod,
    Fintype.card_fin]
  dsimp only at y z u
  nlinarith

/-- Over all grids, strictly more than one tenth of all wires have
an unambiguous fixed triple at every admissible change. -/
theorem tenth (m : ℕ) :
    10 * Fintype.card {e : Edge m // ambiguous e} < 9 * Fintype.card (Edge m) := by
  have pos : 0 < Fintype.card (Edge m) := by
    simp only [Edge, Slot, Axis, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    positivity
  by_cases ev : (m + 2) % 2 = 0
  · have p := half ev
    omega
  by_cases small : m + 2 ≤ 150
  · letI : IsEmpty {e : Edge m // ambiguous e} := ⟨by
      rintro ⟨e, f, c, b, y, hc, hb, x, w, ne⟩
      exact ne (through150 small e f c b y hc hb x w)⟩
    rw [Fintype.card_eq_zero]
    omega
  have ho : m % 2 = 1 := by omega
  exact lt_of_le_of_lt (Nat.mul_le_mul_left 10 (both_card ho (by omega)))
    (pair_count ho (by omega))

end Fault.Grid.Risk
