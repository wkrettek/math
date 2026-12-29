import GridFault.Corners
import GridFault.Families.Cubes
import GridFault.Families.Joint
import GridFault.Local.Count
import GridFault.Odd.Scalars
import GridFault.Parity.Depth
import GridFault.Terminals

/-!
# Identifying a single fault in a square resistor grid

Read `GridFault.Problem` for the physical claim. The parameter `m` is the side
length minus two. This file collects proved families and gives two precise
ways to resume the open problem. The equivalence `all_sizes_iff` retains all
known restrictions listed below. The implication `of_distinct_ratios` gives a
shorter sufficient target.
-/

namespace Fault.Grid

/-- Explicit families, with independent nonnegative exponents. Further extensions
by permitted primes are proved in `Families.Joint` and `Families.Cubes`. -/
inductive Covered : ℕ → Prop where
  | finite {n : ℕ} (lo : 2 ≤ n) (hi : n ≤ 150) : Covered n
  | base32 (a b c : ℕ) : Covered (32 * (19^a * 47^b * 71^c))
  | base64 (a b c d : ℕ) : Covered (64 * (19^a * 23^b * 43^c * 17^d))
  | base128 (a b c d : ℕ) : Covered (128 * (3^a * (29^b * 229^c * 281^d)))
  | joint (a b c d : ℕ) : Covered (128 * 3^a * 5^b * 17^c * 19^d)

variable {m : ℕ}

/-- Every listed side admits unique recovery of the edge and the real conductance. -/
theorem Covered.recovers (h : Covered (m + 2)) : Claim m := by
  generalize hn : m + 2 = n at h
  cases h with
  | finite _ hi => exact through150 (hn.trans_le hi)
  | base32 a b c => exact small_exponents a b c hn
  | base64 a b c d => exact four_exponents a b c d hn
  | base128 a b c d => exact grid128_four a b c d hn
  | joint a b c d => exact grid128_joint_direct a b c d hn

/-- Necessary conditions for a rival to a lower horizontal edge. Neither
site is at a corner. Each site uses the upper, reflected row coordinate. -/
structure EvenCandidate (r : Region) (s u : Site m) (t : ℝ) : Prop where
  other : r ≠ Region.south
  scale : 0 < t
  corners : ¬EndSite s ∧ ¬EndSite u
  separate : ¬Mirrors s u
  horizontal : r = Region.north → AlongOrder s u ∧ t < 1
  cuts : ¬(guardedCut ((m + 2) / 2) s ∧ guardedCut ((m + 2) / 2) u)
  depth : 8 ∣ m + 2 →
    deepEven s ∨ (deepEven u ∧ (r = Region.north → shortCut s + 3 ≤ s.j.val))
  rows : 32 ∣ m + 2 → restricted ((m + 2) / 2) r s u
  residues : ∀ w, m + 2 = 128 * w → Nat.Coprime (2 * 43 * 257) w →
    r = Region.north ∧ Sieve.residual w s u

/-- The five possible region pairs, with the central lines already removed. -/
structure OddCandidate (r q : Region) (s u : Site m) (t : ℝ) : Prop where
  regions : Remaining r q s u
  first : ¬AtA r s
  second : ¬AtA q u
  scale : 0 < t
  distinct : locate r s ≠ locate q u
  corners : ¬cornerPair r q s u
  upper : r = Region.north → q = Region.north → UpperPair s u ∨ UpperPair u s
  northeast : r = Region.north → q = Region.east → Risk.inWindow u
  southwest : r = Region.south → q = Region.west → Risk.inWindow s
  southeast : r = Region.south → q = Region.east →
    PairedOrder s u ∧ (Risk.inWindow s ∨ Risk.inWindow u)

/-- Exclude every surviving south–north, south–west and south–east comparison. -/
def EvenGoal (m : ℕ) : Prop :=
  ∀ r (s u : Site m) t, EvenCandidate r s u t →
    ¬Match3 (locate Region.south s) (locate r u) t

/-- Exclude the five region pairs using the displaced third drive ED. -/
def OddGoal (m : ℕ) : Prop :=
  ∀ r q (s u : Site m) t, OddCandidate r q s u t →
    ¬MatchShift (locate r s) (locate q u) t

theorem even_goal_iff (ev : (m + 2) % 2 = 0) : Claim m ↔ EvenGoal m := by
  constructor
  · exact fun c r s u t p => (even_reduction ev).mp c r s u t p.other p.scale
  intro goal
  by_cases h : m + 2 ≤ 150
  · exact through150 h
  apply (even_reduction ev).mpr
  intro r s u t hr ht e
  obtain ⟨f, g⟩ := green_exists m
  apply goal r s u t _ e
  refine ⟨hr, ht, g.avoid_ends (by omega) hr ht e, g.no_mirror hr ht e, ?_, ?_, ?_, ?_, ?_⟩
  · rintro rfl
    exact ⟨g.along_order ht e, g.along_small ht e⟩
  · exact fun p => guarded_exclude (by omega) (by omega) p.1 p.2 hr ht e
  · intro hd
    exact deep_eight (d := (m + 2) / 2) (by omega) (by omega) hr ht e
  · intro hd
    exact restricted_pair (by omega) (by omega) hr ht e
  · intro w hw cop
    obtain rfl := (grid128_only hw cop hr ht e).1
    exact ⟨rfl, Sieve.narrow (Lattice.Mask.explicit_bridge cop) hw ht e⟩

theorem odd_goal_iff (ho : (m + 2) % 2 = 1) : Claim m ↔ OddGoal m := by
  have red := odd_reduced (show m % 2 = 1 by omega)
  constructor
  · exact fun c r q s u t p h => p.distinct (red.mp c r q s u t p.regions p.first p.second p.scale h)
  intro goal
  by_cases h : m + 2 ≤ 150
  · exact through150 h
  apply red.mpr
  intro r q s u t ok a b ht e
  by_contra ne
  apply goal r q s u t _ e
  refine ⟨ok, a, b, ht, ne, fun z => corner_separate z e, ?_, ?_, ?_, ?_⟩
  · rintro rfl rfl
    have h : s ≠ u := fun eq => ne (congrArg (locate Region.north) eq)
    rcases le_total s.i u.i with le | le
    · exact .inl (upper_indices ht e le h)
    · exact .inr (upper_indices (inv_pos.mpr ht) (e.reverse ht) le h.symm)
  · rintro rfl rfl
    exact Risk.east_north (by omega) (inv_pos.mpr ht) (e.reverse ht)
  · rintro rfl rfl
    exact Risk.west_south (by omega) (inv_pos.mpr ht) (e.reverse ht)
  · rintro rfl rfl
    exact ⟨southeast_order (by omega) ht e,
      (Risk.east_south (by omega) (inv_pos.mpr ht) (e.reverse ht)).symm⟩

/-- Exact open target. Neither side of this equivalence is asserted unconditionally. -/
theorem all_sizes_iff : (∀ m, Claim m) ↔
    (∀ m, ¬Covered (m + 2) → (m + 2) % 2 = 0 → EvenGoal m) ∧
    (∀ m, ¬Covered (m + 2) → (m + 2) % 2 = 1 → OddGoal m) := by
  constructor
  · exact fun h => ⟨fun m _ ev => (even_goal_iff ev).mp (h m),
                      fun m _ ho => (odd_goal_iff ho).mp (h m)⟩
  rintro ⟨e, o⟩ m
  by_cases h : Covered (m + 2)
  · exact h.recovers
  rcases Nat.mod_two_eq_zero_or_one (m + 2) with ev | ho
  · exact (even_goal_iff ev).mpr (e m h ev)
  · exact (odd_goal_iff ho).mpr (o m h ho)

/-- A stronger sufficient target using only a scalar per off-axis horizontal slot. -/
theorem of_distinct_ratios
    (h : ∀ m, ¬Covered (m + 2) → ∀ i j : Slot m, i.2 ≠ i.2.rev → j.2 ≠ j.2.rev →
      Choice.invariant i = Choice.invariant j → i = j) : ∀ m, Claim m := by
  intro m
  by_cases a : Covered (m + 2)
  · exact a.recovers
  exact Choice.of_invariant (h m a)

end Fault.Grid
