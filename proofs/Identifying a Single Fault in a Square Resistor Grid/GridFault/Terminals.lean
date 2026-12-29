import GridFault.Readings

/-!
# Sharp lower bounds on pair measurements and terminal locations
-/

noncomputable section

/- Every valid fixed plan must touch each corner. This does not assume that the
other probe endpoints are on the boundary. -/
namespace Fault.Grid
variable {m : ℕ} {I : Type}

def Touch (p : Port (Node m)) (a : Node m) := p.1 = a ∨ p.2 = a
def Covers (P : I → Port (Node m)) (a : Node m) := ∃ i, Touch (P i) a

def east (m) : Edge m := .inl (0, 0)
def south (m) : Edge m := .inr (0, 0)

private theorem at_A (e : Edge m) (h : e ∉ ({east m, south m} : Finset (Edge m))) :
    drop (link m e) (basisAt (A m)) = 0 := by
  rcases e with ⟨i, j⟩ | ⟨i, j⟩ <;>
    simp [east, south] at h <;>
    simp [basisAt, link, A, Fin.castSucc_eq_zero_iff]
  · exact h
  · exact fun hj hi => h hi hj

theorem series_A {p : Port (Node m)} (miss : ¬ Touch p (A m)) {x}
    (hx : Drives (link m) one p x) :
    (drop (link m (east m)) x)^2 = (drop (link m (south m)) x)^2 := by
  have hzero : drop p (basisAt (A m)) = 0 := by
    simp [Touch] at miss
    simp [basisAt, miss.1, miss.2]
  rw [← show energy (link m) one x = drop p from hx, energy_apply] at hzero
  let f := fun e => one e * drop (link m e) x * drop (link m e) (basisAt (A m))
  have he : ∑ e ∈ ({east m, south m} : Finset (Edge m)), f e =
      ∑ e, f e := Finset.sum_subset (Finset.subset_univ _)
        (fun i _ hi => by unfold f; rw [at_A i hi, mul_zero])
  have hne : east m ≠ south m := by simp [east, south]
  rw [Finset.sum_pair hne, show ∑ e, f e = 0 from hzero] at he
  have h1 : drop (link m (east m)) (basisAt (A m)) = 1 := by
    simp [basisAt, link, A, east]
  have h2 : drop (link m (south m)) (basisAt (A m)) = 1 := by
    simp [basisAt, link, A, south]
  simp only [f, h1, h2, one, one_mul, mul_one] at he
  rw [eq_neg_of_add_eq_zero_left he, neg_sq]

theorem must_touch {c : ℝ} (hc : 0 ≤ c) (P : I → Port (Node m)) (hid : Locates P c)
    (S : Reflection m) : Covers P (S.node (A m)) := by
  by_contra h
  have hne : S.edge (east m) ≠ S.edge (south m) :=
    S.edges.injective.ne (by simp [east, south])
  have hr : selfR (S.edge (east m)) = selfR (S.edge (south m)) := by
    rw [S.selfR_eq, S.selfR_eq]
    exact ((transposition m).selfR_eq (east m)).symm
  refine collision (P := P) hc hne hr (fun i x hx => ?_) hid
  rw [S.drop_sq, S.drop_sq]
  apply series_A _ (S.move hx)
  rintro (hu | hv)
  · exact h ⟨i, Or.inl ((S.nodes _).symm.trans (congrArg S.node hu))⟩
  · exact h ⟨i, Or.inr ((S.nodes _).symm.trans (congrArg S.node hv))⟩

theorem corners_known {c : ℝ} (hc : 0 ≤ c) (P : I → Port (Node m)) (hid : Locates P c) :
    Covers P (A m) ∧ Covers P (B m) ∧ Covers P (C m) ∧ Covers P (D m) := by
  refine ⟨must_touch hc _ hid (transposition m), ?_, ?_, ?_⟩
  · simpa [reflectX, A, B] using must_touch hc _ hid (reflectX m)
  · simpa [reflectY, A, C] using must_touch hc _ hid (reflectY m)
  · simpa [turn, A, D] using must_touch hc _ hid (turn m)

end Fault.Grid

namespace Fault.Grid
variable {m : ℕ}

private def Fixes (S : Reflection m) (p : Port (Node m)) := S.pair p = p.swap

private lemma hit_two {p : Port (Node m)} {a b}
    (ha : Touch p a) (hb : Touch p b) (hne : a ≠ b) :
    p = (a, b) ∨ p = (b, a) := by
  rcases ha with h | h <;> rcases hb with g | g
  · exact (hne (h.symm.trans g)).elim
  · exact Or.inl (Prod.ext h g)
  · exact Or.inr (Prod.ext g h)
  · exact (hne (h.symm.trans g)).elim

private lemma hit_three {p : Port (Node m)} {a b c}
    (ha : Touch p a) (hb : Touch p b) (hab : a ≠ b)
    (hac : a ≠ c) (hbc : b ≠ c) : ¬ Touch p c := by
  rcases hit_two ha hb hab with rfl | rfl <;> simp [Touch, hac, hbc]

private lemma fixes_two (S : Reflection m) {p : Port (Node m)} {a b}
    (ha : Touch p a) (hb : Touch p b) (hne : a ≠ b)
    (hs : S.node a = b) : Fixes S p := by
  have h : S.node b = a := by rw [← hs, S.nodes a]
  rcases hit_two ha hb hne with rfl | rfl <;> simp [Fixes, Reflection.pair, hs, h]

private theorem find_symmetry (p q : Port (Node m)) (ha : Touch p (A m))
    (hb : Touch p (B m) ∨ Touch q (B m))
    (hc : Touch p (C m) ∨ Touch q (C m))
    (hd : Touch p (D m) ∨ Touch q (D m)) :
    ∃ S : Reflection m, ∃ e, e ≠ S.edge e ∧ Fixes S p ∧ Fixes S q := by
  have nz : (0 : Axis m) ≠ Fin.last (m + 1) := by
    intro h
    have := congrArg Fin.val h
    simp at this
  have ab : A m ≠ B m := fun h => nz (congrArg Prod.fst h)
  have ac : A m ≠ C m := fun h => nz (congrArg Prod.snd h)
  have ad : A m ≠ D m := fun h => nz (congrArg Prod.fst h)
  have bc : B m ≠ C m := by simp [B, C, nz]
  have bd : B m ≠ D m := by simp [B, D, nz]
  have cd : C m ≠ D m := by simp [C, D, nz]
  rcases hb with b | b
  · exact ⟨reflectX m, south m, by simp [reflectX, south, Prod.ext_iff, nz],
      fixes_two _ ha b ab (by simp [reflectX, A, B]),
      fixes_two _ (hc.resolve_left (hit_three ha b ab ac bc))
        (hd.resolve_left (hit_three ha b ab ad bd)) cd (by simp [reflectX, C, D])⟩
  rcases hc with c | c
  · exact ⟨reflectY m, east m, by simp [reflectY, east, Prod.ext_iff, nz],
      fixes_two _ ha c ac (by simp [reflectY, A, C]),
      fixes_two _ b (hd.resolve_left (hit_three ha c ac ad cd)) bd
        (by simp [reflectY, B, D])⟩
  exact ⟨turn m, east m, by simp [turn, east, Prod.ext_iff, nz],
    fixes_two _ ha (hd.resolve_right (hit_three b c bc bd cd)) ad (by simp [turn, A, D]),
    fixes_two _ b c bc (by simp [turn, B, C])⟩

/-- Two predetermined pair resistances, even with interior probes, are insufficient. -/
theorem two_known {z : ℝ} (hz : 0 ≤ z) (P : Fin 2 → Port (Node m)) :
    ¬ Locates P z := by
  intro hid
  obtain ⟨a, b, c, d⟩ := corners_known hz P hid
  simp only [Covers, Fin.exists_fin_two] at a b c d
  rcases a with a | a
  · obtain ⟨S, e, ne, g, h⟩ := find_symmetry _ _ a b c d
    exact symmetric_failure hz S e ne
      (Fin.forall_fin_two.mpr ⟨Or.inr g, Or.inr h⟩) hid
  · obtain ⟨S, e, ne, g, h⟩ := find_symmetry (P 1) (P 0) a b.symm c.symm d.symm
    exact symmetric_failure hz S e ne
      (Fin.forall_fin_two.mpr ⟨Or.inr h, Or.inr g⟩) hid

theorem two_insufficient (P : Fin 2 → Port (Node m)) :
    ¬ Identifies (link m) P :=
  fun h => two_known le_rfl P (locates_break h)

end Fault.Grid

/- On an odd grid the two vertical edges above and below the center
give identical responses for every corner pair, even for equal faults. -/
namespace Fault.Grid

def Corner {m} (v : Node m) : Prop := v = A m ∨ v = B m ∨ v = C m ∨ v = D m

def middle (k : ℕ) : Axis (2 * k + 1) := ⟨k + 1, by omega⟩
def upper (k : ℕ) : Edge (2 * k + 1) := .inr (⟨k, by omega⟩, middle k)
def lower (k : ℕ) : Edge (2 * k + 1) := (reflectY _).edge (upper k)

theorem distinct (k : ℕ) : upper k ≠ lower k := by
  intro h
  have he := congrArg (fun p => p.1.val) (Sum.inr.inj h)
  simp only [Fin.val_rev] at he
  omega

theorem middle_fix (k : ℕ) : (middle k).rev = middle k := by
  apply Fin.ext
  simp only [Fin.val_rev, middle]
  omega

private theorem corner_equal (k : ℕ) (y : Potential (Node (2 * k + 1)))
    (hy : Drives (link _) one (link _ (upper k)) y)
    (u v : Node (2 * k + 1)) (hu : (reflectX _).node u = v) :
    y u = y v := by
  let p := link _ (upper k)
  have hp : (reflectX _).pair p = p := by
    simp [Reflection.pair, p, upper, link, reflectX, middle_fix]
  have hmove := (reflectX _).move hy
  rw [show (reflectX _).pair (link _ (upper k)) = _ from hp] at hmove
  obtain ⟨x, hx⟩ := healthy_exists _ (robust _) (u, v)
  have h0 := (reciprocity _ _ hx hy).trans (reciprocity _ _ hx hmove).symm
  have hv : (reflectX _).node v = u := hu ▸ (reflectX _).nodes u
  simp only [drop_apply, Function.comp_apply, hu, hv] at h0
  linarith

theorem center_mates (k : ℕ) {u v : Node (2 * k + 1)} (hu : Corner u) (hv : Corner v)
    {x} (hx : Drives (link _) one (u, v) x) :
    drop (link _ (upper k)) x = drop (link _ (lower k)) x := by
  obtain ⟨y, hy⟩ := healthy_exists _ (robust _) (link _ (upper k))
  have hab := corner_equal k y hy (A _) (B _) (by simp [reflectX, A, B])
  have hcd := corner_equal k y hy (C _) (D _) (by simp [reflectX, C, D])
  have plus (w : Node (2 * k + 1)) (hw : Corner w) :
      y w + y ((reflectY _).node w) = y (A _) + y (C _) := by
    rcases hw with rfl | rfl | rfl | rfl <;>
      simp [reflectY, A, B, C, D] at * <;> linarith
  have hmove := (reflectY _).move hy
  have he : (reflectY _).pair (link _ (upper k)) = (link _ (lower k)).swap := by
    have aux (i : Fin (2 * k + 1 + 1)) (j : Axis (2 * k + 1)) :
        (reflectY _).pair (link _ (.inr (i, j))) = (link _ (.inr (i.rev, j))).swap := by
      simp [Reflection.pair, reflectY, link, Fin.rev_castSucc, Fin.rev_succ]
    exact aux ⟨k, by omega⟩ (middle k)
  rw [he] at hmove
  have h1 := reciprocity _ _ hy hx
  have h2 := reciprocity _ _ hmove hx
  simp only [drop_apply, Prod.fst_swap, Prod.snd_swap, Function.comp_apply] at h1 h2 ⊢
  linarith [plus u hu, plus v hv]

theorem odd_known {c : ℝ} (hc : 0 ≤ c) (k : ℕ) {I : Type} (P : I → Port (Node (2 * k + 1)))
    (corner : ∀ i, Corner (P i).1 ∧ Corner (P i).2) :
    ¬ Locates P c :=
  collision hc (distinct k) ((reflectY _).selfR_eq (upper k)).symm fun i _ hx => congrArg (fun w : ℝ => w^2)
    (center_mates k (corner i).1 (corner i).2 hx)

/- Exact minimum number of *terminal locations*. This allows any number
of predetermined pair measurements between members of the chosen set. -/

variable {m : ℕ}

def corners (m : ℕ) : Finset (Node m) := {A m, B m, C m, D m}

theorem is_corner (x : Node m) : x ∈ corners m ↔ Corner x := by
  simp [corners, Corner]

theorem card_corners (m) : (corners m).card = 4 := by
  have ne : (0 : Axis m) ≠ Fin.last (m + 1) := by simp
  unfold corners
  rw [Finset.card_insert_of_not_mem, Finset.card_insert_of_not_mem,
      Finset.card_insert_of_not_mem, Finset.card_singleton] <;>
    simp [A, B, C, D, ne, Ne.symm ne, Prod.ext_iff]

def Supported (T : Finset (Node m)) : Prop :=
  ∃ (I : Type) (P : I → Port (Node m)),
    (∀ i, (P i).1 ∈ T ∧ (P i).2 ∈ T) ∧ Identifies (link m) P

def KnownSupported (T : Finset (Node m)) : Prop :=
  ∃ (I : Type) (P : I → Port (Node m)) (z : ℝ), 0 ≤ z ∧
    (∀ i, (P i).1 ∈ T ∧ (P i).2 ∈ T) ∧ Locates P z

theorem Supported.known {T : Finset (Node m)} (h : Supported T) : KnownSupported T := by
  obtain ⟨I, P, a, b⟩ := h
  exact ⟨I, P, 0, le_rfl, a, locates_break b⟩

/-- Achievability with unknown value, lower bound even for a known value. -/
def MinTerminals (m n : ℕ) : Prop :=
  (∃ T : Finset (Node m), Supported T ∧ T.card = n) ∧
  ∀ T : Finset (Node m), KnownSupported T → n ≤ T.card

theorem KnownSupported.contains {T : Finset (Node m)} (s : KnownSupported T) :
    corners m ⊆ T := by
  obtain ⟨I, P, z, hz, h, hid⟩ := s
  have mem (x) (hx : Covers P x) : x ∈ T := by
    obtain ⟨i, ha | hb⟩ := hx
    · exact ha ▸ (h i).1
    · exact hb ▸ (h i).2
  obtain ⟨a, b, c, d⟩ := corners_known hz _ hid
  intro x hx
  rcases (is_corner _).mp hx with rfl | rfl | rfl | rfl
  · exact mem _ a
  · exact mem _ b
  · exact mem _ c
  · exact mem _ d

theorem terminal_even (he : (m + 2) % 2 = 0) : MinTerminals m 4 := by
  refine ⟨⟨corners m, ⟨Region, sides m, ?_, four_even he⟩, card_corners _⟩, ?_⟩
  · intro i
    cases i <;> simp [sides, corners]
  · intro T h
    rw [← card_corners m]
    exact Finset.card_le_card h.contains

theorem terminal_odd (k : ℕ) : MinTerminals (2 * k + 1) 5 := by
  have lo (T : Finset (Node (2 * k + 1))) (h : KnownSupported T) : 5 ≤ T.card := by
    have lt : corners _ ⊂ T := by
      refine ⟨h.contains, ?_⟩
      intro sub
      obtain ⟨I, P, z, hz, hP, hid⟩ := h
      exact odd_known hz k P (fun i =>
        ⟨(is_corner _).mp (sub (hP i).1), (is_corner _).mp (sub (hP i).2)⟩) hid
    have h' := Finset.card_lt_card lt
    rw [card_corners] at h'
    exact h'
  let T := insert (E (2 * k + 1)) (corners (2 * k + 1))
  have h : Supported T := by
    refine ⟨Option Region, five _, ?_, five_all _⟩
    rintro (_ | p)
    · simp [T, five, displaced, corners]
    · cases p <;> simp [T, five, sides, corners]
  refine ⟨⟨T, h, le_antisymm ?_ (lo T h.known)⟩, lo⟩
  have up := Finset.card_insert_le (E (2 * k + 1)) (corners (2 * k + 1))
  rw [card_corners] at up
  exact up

theorem minimum_terminals (m : ℕ) :
    MinTerminals m (if (m + 2) % 2 = 0 then 4 else 5) := by
  split
  · exact terminal_even (by assumption)
  · have eq : m = 2 * (m / 2) + 1 := by omega
    rw [eq]
    exact terminal_odd _

end Fault.Grid
