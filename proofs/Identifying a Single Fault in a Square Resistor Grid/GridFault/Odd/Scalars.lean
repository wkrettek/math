import GridFault.Odd.Half
import GridFault.Odd.Reduction

/-!
# Tests using a single integer on odd grids

An `OddTable` supplies primitive integer representatives of the three
absolute currents. Matching representatives agree entry by entry.
The last two sufficiency tests use the displaced entry or the total.
-/

noncomputable section

/- In odd order a signed plane congruence can rule out the sign changes
caused by taking absolute values. No primality assumption is needed. -/
namespace Fault.Grid
open Region

structure Plane where
  d : ℤ
  x : ℤ
  y : ℤ
  z : ℤ

namespace Plane

variable {m : ℕ} {r q : Region} {s u : Site m} {t : ℝ}

/-- The signs below are attached to the fixed horizontal and vertical probes.
The edge AB adjacent to A will be handled separately. -/
def equation (P : Plane) (r : Region) (a b c : ℤ) : Prop :=
  P.d ∣ (if r = east then -(P.x * a) else P.x * a) +
        (if r = south then -(P.y * b) else P.y * b) + P.z * c

def passes (P : Plane) (r : Region) (a b c : ℤ) : Prop :=
  P.equation r a b c ∧
  ((r = north ∨ r = west) → ¬ P.d ∣ 2 * P.x * a) ∧
  (r = south → ¬ P.d ∣ 2 * P.y * b) ∧
  (r = south → ¬ P.d ∣ 2 * P.z * c)

theorem exclude (P : Plane) {a b c : ℤ} (h : P.passes r a b c) (k : P.passes q a b c) :
    ¬((r = north ∨ r = west) ∧ q = east ∨ r = south ∧ (q = west ∨ q = east)) := by
  have l := h.1
  have v := k.1
  rintro (⟨e, rfl⟩|⟨rfl, e⟩)
  · apply h.2.1 e
    rcases e with rfl|rfl <;> simp only [equation, reduceCtorEq, if_false, if_true] at l v <;>
      convert dvd_sub l v using 1 <;> ring
  rcases e with rfl|rfl <;> simp only [equation, reduceCtorEq, if_false, if_true] at l v
  · apply h.2.2.1 rfl
    convert dvd_sub v l using 1
    ring
  · apply h.2.2.2 rfl
    convert dvd_add v l using 1
    ring

def admits (P : Plane) (r : Region) (s : Site m) :=
  ∃ p : OddLabel (locate r s), P.passes r p.a p.b p.c

theorem separate (P : Plane) (a : P.admits r s) (b : P.admits q u)
    (v : (r = north ∨ r = west) ∧ q = east ∨ r = south ∧ (q = west ∨ q = east))
    (ht : 0 < t) (e : MatchShift (locate r s) (locate q u) t) : False := by
  obtain ⟨i, x⟩ := a
  obtain ⟨j, y⟩ := b
  obtain ⟨_, u₁, u₂, u₃⟩ := e.integer ht i j
  rw [u₁, u₂, u₃] at x
  exact P.exclude x y v

end Plane
end Fault.Grid

/- A congruence checked once per location removes four of the five
families of comparisons. Only pairs of upper horizontal wires remain. -/
namespace Fault.Grid
open Region

variable {m : ℕ}

def UpperPair (s u : Site m) :=
  s.i ≤ u.i ∧ s.j ≠ u.j ∧ (s.i ≤ s.i.rev → s.i < u.i ∧ u.j < s.j)

theorem upper_indices {s u : Site m} {t : ℝ} (ht : 0 < t)
    (e : MatchShift (locate north s) (locate north u) t)
    (h : s.i ≤ u.i) (v : s ≠ u) : UpperPair s u := by
  obtain ⟨f, g⟩ := green_exists m
  refine ⟨h, ?_, fun a => g.upper_order ht e h a v⟩
  intro y
  rcases h.eq_or_lt with x|x
  · have q : s = u := by cases s; cases u; simp_all only [Site.mk.injEq, and_self]
    contradiction
  have d := g.upper_slope ht e
  rw [y] at d
  exact (g.slope_falls x u.upper).ne d.symm

def Plane.Cover (P : Plane) (m : ℕ) :=
  ∀ (r : Region) (s : Site m), ¬AtA r s → P.admits r s

def UpperSeparated (m : ℕ) :=
  ∀ (s u : Site m) (t : ℝ), UpperPair s u → s ≠ home m → u ≠ home m → 0 < t →
    ¬ MatchShift (locate north s) (locate north u) t

theorem odd_plane {P : Plane} (ho : m % 2 = 1) (cert : P.Cover m) :
    Claim m ↔ UpperSeparated m := by
  constructor
  · intro h s u t p _ _ ht e
    have k := (odd_reduction (by omega : (m + 2) % 2 ≠ 0)).mp h _ _ t
      (locate_off ..) (locate_off ..) ht e
    simp only [locate, Sum.inl.injEq, Prod.mk.injEq] at k
    exact p.2.1 k.2
  intro w
  apply (odd_reduced ho).mpr
  intro r q s u t v a b ht h
  have x := cert r s a
  have y := cert q u b
  cases v with
  | nn =>
    by_cases l : s = u
    · rw [l]
    have c : s ≠ home m := fun z => a ⟨.inl rfl, z⟩
    have d : u ≠ home m := fun z => b ⟨.inl rfl, z⟩
    rcases le_total s.i u.i with k|k
    · exact (w s u t (upper_indices ht h k l) c d ht h).elim
    · have r := h.reverse ht
      exact (w u s _ (upper_indices (inv_pos.mpr ht) r k (Ne.symm l)) d c
        (inv_pos.mpr ht) r).elim
  | ne => exact (P.separate x y (.inl ⟨.inl rfl, rfl⟩) ht h).elim
  | sw => exact (P.separate x y (.inr ⟨rfl, .inl rfl⟩) ht h).elim
  | se => exact (P.separate x y (.inr ⟨rfl, .inr rfl⟩) ht h).elim
  | we _ => exact (P.separate x y (.inl ⟨.inr rfl, rfl⟩) ht h).elim

/- After the congruence test, the primitive difference of the first
two readings can be used for all remaining comparisons. -/

def UpperLabel (m : ℕ) := ∀ s : Site m, OddLabel (locate north s)

def spread (l : UpperLabel m) (s : Site m) : ℤ := (l s).a - (l s).b

theorem odd_difference {P : Plane} (ho : m % 2 = 1) (cert : P.Cover m)
    (l : UpperLabel m)
    (test : ∀ s u, UpperPair s u → s ≠ home m → u ≠ home m → spread l s ≠ spread l u) :
    Claim m := by
  apply (odd_plane ho cert).mpr
  intro s u t a b c ht e
  obtain ⟨_, x, y, _⟩ := e.integer ht (l s) (l u)
  exact test s u a b c (by rw [spread, spread, x, y])

end Fault.Grid

/- Two independent ways to remove a comparison of upper wires. -/
namespace Fault.Grid
open Region

variable {m : ℕ} {s u : Site m} {t : ℝ}

theorem upper_step (ho : m % 2 = 1) (l : UpperLabel m) (ht : 0 < t)
    (e : MatchShift (locate north s) (locate north u) t)
    (a : s.i < u.i) (b : u.i ≤ u.i.rev) : (l s).step < (l u).step := by
  let j := ix (m + 1) (m / 2 + 1)
  have h : j.rev = j := by
    unfold j
    rw [Fin.ext_iff, Fin.val_rev, ix_val (by omega : m / 2 + 1 ≤ m + 1)]
    omega
  obtain ⟨f, g⟩ := green_exists m
  have z := g.upper_small h ht e a b
  rw [(e.integer ht (l s) (l u)).1]
  exact mul_lt_of_lt_one_left (l u).pos z

theorem odd_screen {P : Plane} (ho : m % 2 = 1) (cert : P.Cover m)
    (l : UpperLabel m)
    (test : ∀ s u, UpperPair s u → s ≠ home m → u ≠ home m →
      spread l s ≠ spread l u ∨ (s.i < u.i ∧ u.i ≤ u.i.rev ∧ (l u).step ≤ (l s).step)) :
    Claim m := by
  apply (odd_plane ho cert).mpr
  intro s u t a b c ht e
  rcases test s u a b c with d|⟨x, y, z⟩
  · obtain ⟨_, x, y, _⟩ := e.integer ht (l s) (l u)
    exact d (by rw [spread, spread, x, y])
  exact (not_le_of_gt (upper_step ho l ht e x y)) z

end Fault.Grid

/- At an odd side the primitive ED coordinate alone can be used,
after removing two pairs forced by corner conservation. -/
namespace Fault.Grid
open Region
variable {m : ℕ} {r q : Region} {s u : Site m} {t : ℝ}

def farHome (m : ℕ) : Site m := ⟨(0 : Row m).rev, 0, upper_start m⟩

def cornerPair (r q : Region) (s u : Site m) :=
  (r = south ∧ q = west ∧ s = home m ∧ u = farHome m) ∨
  (r = north ∧ q = east ∧ s = farHome m ∧ u = home m)

theorem corner_separate (v : cornerPair r q s u) :
    ¬MatchShift (locate r s) (locate q u) t := by
  obtain ⟨f, g⟩ := green_exists m
  have z := g.side_pos (0 : Row m).rev (upper_start m)
  rintro ⟨a, b, _⟩
  rcases v with ⟨rfl, rfl, rfl, rfl⟩|⟨rfl, rfl, rfl, rfl⟩ <;>
    simp only [g.table, pattern, X, Y, Z, home, farHome, Fin.rev_rev, bottom_rev, g.corner_flux.1] at a b
  · have h : t = 1 := mul_right_cancel₀ z.ne' (a.symm.trans (one_mul _).symm)
    rw [h] at b
    linarith
  have h : t = 1 := mul_right_cancel₀ z.ne' (b.symm.trans (one_mul _).symm)
  rw [h] at a
  linarith

abbrev OddTable (m : ℕ) := ∀ r (s : Site m), OddLabel (locate r s)

theorem odd_ed (ho : m % 2 = 1) (l : OddTable m)
    (test : ∀ r q s u, Remaining r q s u → ¬AtA r s → ¬AtA q u →
      (l r s).c = (l q u).c → locate r s = locate q u ∨ cornerPair r q s u) : Claim m := by
  apply (odd_reduced ho).mpr
  intro r q s u _ v a b ht h
  exact (test r q s u v a b (h.integer ht (l r s) (l q u)).2.2.2).resolve_right
    (fun p => corner_separate p h)

theorem odd_total (ho : m % 2 = 1) (l : OddTable m)
    (test : ∀ r q s u, Remaining r q s u → ¬AtA r s → ¬AtA q u →
      (l r s).total = (l q u).total → locate r s = locate q u ∨ cornerPair r q s u) : Claim m := by
  apply (odd_reduced ho).mpr
  intro r q s u _ v a b ht h
  obtain ⟨_, x, y, z⟩ := h.integer ht (l r s) (l q u)
  exact (test r q s u v a b (by rw [PrimitiveRay.total, PrimitiveRay.total, x, y, z])).resolve_right
    (fun p => corner_separate p h)

end Fault.Grid
