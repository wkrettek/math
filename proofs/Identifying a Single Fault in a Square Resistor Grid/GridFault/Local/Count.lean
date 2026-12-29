import GridFault.Local.Positions

/-!
# Counting possible ambiguities on multiples of 32 and 128

The marked rows and the nineteen folded residues give two different
ways to encode one horizontal member of each possible pair. Each
site code needs two more bits, one to choose a row reflection and
one to choose that wire or its partner.
-/

noncomputable section

namespace Fault.Grid.Risk
open Region Arithmetic.Q2.Cut
open scoped Classical

variable {m l : ℕ}

theorem count_horizontal {α : Type} [Fintype α] (ev : (m + 2) % 2 = 0)
    (P : Site m → Prop) (tag : α → Site m → Prop)
    (one : ∀ {k s u}, tag k s → tag k u → s = u)
    (get : ∀ {s}, P s → ∃ k, tag k s)
    (hit : ∀ {r s u t}, r ≠ south → 0 < t → Match3 (locate south s) (locate r u) t →
      P s ∨ (r = north ∧ P u)) :
    Fintype.card {e : Edge m // ambiguous e} ≤ 4 * Fintype.card α := by
  let pick (k : α × Bool) := if k.2 then north else south
  have bound := count_codes ev pick (fun k => tag k.1) (fun a b => one a b) (by
    intro r s u t hr ht e
    rcases hit hr ht e with p | ⟨rfl, p⟩
    · obtain ⟨k, a⟩ := get p
      exact .inl ⟨(k, false), rfl, a⟩
    obtain ⟨k, a⟩ := get p
    exact .inr ⟨(k, true), rfl, a⟩)
  rw [Fintype.card_prod, Fintype.card_bool] at bound
  omega

/- For n = 32l the permitted distances from the middle are 1, 10, 23, 32
modulo 32. There is one per block of eight. At block w the number of
possible folded cuts is 4l - 2w - 1 minus one extra for w ≡ 2, 3 mod 4. -/
namespace Band

def block (l j : ℕ) := (16 * l - 1 - j) / 8

def skipped (w : ℕ) := 2 * (w / 4) + (w % 4 - 2)

def offset (l w : ℕ) : ℤ := (4 * (l : ℤ) - w) * w - skipped w

def index (l i j : ℕ) := offset l (block l j) + ((i / 4 : ℕ) : ℤ)

theorem step (l w : ℕ) :
    offset l (w + 1) = offset l w + 4 * l - 2 * w - 1 - ((w % 4 / 2 : ℕ) : ℤ) := by
  have h : skipped (w + 1) = skipped w + w % 4 / 2 := by unfold skipped; omega
  unfold offset
  rw [h]
  push_cast
  ring

theorem increasing {a b : ℕ} (h : a ≤ b) (p : b ≤ 2 * l) : offset l a ≤ offset l b := by
  induction b, h using Nat.le_induction with
  | base => exact le_rfl
  | succ b _ ih =>
    have := ih (by omega)
    rw [step]
    omega

variable {i j k r : ℕ}

theorem interval (h : j < 16 * l) (p : selected (16 * l) i j) :
    offset l (block l j) ≤ index l i j ∧ index l i j < offset l (block l j + 1) := by
  unfold index
  rw [step]
  unfold block selected at *
  omega

theorem injective (h : j < 16 * l) (g : r < 16 * l)
    (p : selected (16 * l) i j) (q : selected (16 * l) k r)
    (v : index l i j = index l k r) : i = k ∧ j = r := by
  obtain ⟨a, b⟩ := interval h p
  obtain ⟨c, d⟩ := interval g q
  have e : block l j = block l r := by
    rcases lt_trichotomy (block l j) (block l r) with t | t | t
    · have := increasing (show block l j + 1 ≤ block l r from t)
        (by unfold block; omega : block l r ≤ 2 * l)
      omega
    · exact t
    have := increasing (show block l r + 1 ≤ block l j from t)
      (by unfold block; omega : block l j ≤ 2 * l)
    omega
  unfold index at v
  rw [e] at v
  unfold selected at p q
  unfold block at e
  omega

abbrev Code (l : ℕ) := Fin (offset l (2 * l)).toNat × Bool

def tag (l : ℕ) (k : Code l) (s : Site m) :=
  markedRow (16 * l) s ∧ index l (shortCut s) s.j.val = k.1.val ∧ decide (s.i ≤ s.i.rev) = k.2

theorem count (n : m + 2 = 32 * l) :
    Fintype.card {e : Edge m // ambiguous e} ≤ 8 * (offset l (2 * l)).toNat := by
  have bound (s : Site m) : s.j.val < 16 * l := by
    have h := under_row s
    unfold rows at h
    omega
  have one {k : Code l} {s u : Site m} (a : tag l k s) (b : tag l k u) : s = u := by
    obtain ⟨v, w⟩ := injective (bound s) (bound u) a.1 b.1 (a.2.1.trans b.2.1.symm)
    have t := a.2.2.trans b.2.2.symm
    simp only [decide_eq_decide, Fin.le_def, Fin.val_rev] at t
    unfold shortCut at v
    rw [Fin.val_rev, Fin.val_rev] at v
    exact same_site (by omega) w
  have get {s : Site m} (p : markedRow (16 * l) s) : ∃ k, tag l k s := by
    obtain ⟨a, b⟩ := interval (bound s) p
    have h : block l s.j.val + 1 ≤ 2 * l := by unfold block; omega
    have z : 0 ≤ offset l (block l s.j.val) := by
      simpa [offset, skipped] using increasing (Nat.zero_le _) (show block l s.j.val ≤ 2 * l by omega)
    have := increasing h le_rfl
    exact ⟨(⟨(index l (shortCut s) s.j.val).toNat, by omega⟩, _), p, by dsimp; omega, rfl⟩
  have b := count_horizontal (by omega) (markedRow (m := m) (16 * l)) (tag l) one get (by
    intro r s u t hr ht e
    rcases restricted_pair (d := 16 * l) (by omega) (by omega) hr ht e with ⟨rfl, p | p⟩ | ⟨_, p, _⟩
    · exact .inl p
    · exact .inr ⟨rfl, p⟩
    exact .inl p)
  simp only [Code, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool] at b
  omega

end Band

/-- Fewer than one wire in 64 can have a rival on any multiple of 32. -/
theorem density32 (h : 32 ∣ m + 2) :
    64 * Fintype.card {e : Edge m // ambiguous e} < Fintype.card (Edge m) := by
  have e : Fintype.card (Edge m) = 2 * ((m + 2) * (m + 1)) := by
    simp only [Edge, Slot, Axis, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    ring
  rw [e]
  obtain ⟨l, n⟩ := h
  by_cases small : l ≤ 1
  · letI : IsEmpty {e : Edge m // ambiguous e} := ⟨by
      rintro ⟨e, f, c, b, y, hc, hb, x, w, ne⟩
      exact ne (through150 (by omega) e f c b y hc hb x w)⟩
    rw [Fintype.card_eq_zero]
    simp
  have v := Band.count n
  have ht : Band.offset l (2 * l) = 4 * (l : ℤ)^2 - Band.skipped (2 * l) := by
    unfold Band.offset
    push_cast
    ring
  have nn : 0 ≤ Band.offset l (2 * l) := by
    simpa [Band.offset, Band.skipped] using
      Band.increasing (Nat.zero_le (2 * l)) (le_refl (2 * l))
  rw [ht] at v nn
  have k : 8 * Band.skipped (2 * l) > l := by unfold Band.skipped; omega
  have z : 2 * ((m + 2) * (m + 1)) + 64 * l = 2048 * l^2 := by
    rw [n]
    nlinarith
  zify at z ⊢
  omega

end Fault.Grid.Risk

namespace Fault.Grid.Sieve
open Region Risk Lattice
open scoped Classical

variable {m u : ℕ} {s v : Site m}

abbrev Code (u : ℕ) := Fin holes19.length × Fin (2 * u) × Fin u

def tag (u : ℕ) (k : Code u) (s : Site m) :=
  holes19.get k.1 = Deep.folded ((s.i.val + 1) % 128) (s.j.val % 128) ∧
    k.2.1.val = (s.i.val + 1) / 64 ∧ k.2.2.val = s.j.val / 64

theorem site_eq (h : Deep.folded ((s.i.val + 1) % 128) (s.j.val % 128) =
                    Deep.folded ((v.i.val + 1) % 128) (v.j.val % 128))
    (i : (s.i.val + 1) / 64 = (v.i.val + 1) / 64) (j : s.j.val / 64 = v.j.val / 64) : s = v := by
  simp only [Deep.folded, Prod.mk.injEq] at h
  have k : s.i = v.i := Fin.ext (by omega)
  have l : s.j = v.j := Fin.ext (by omega)
  cases s; cases v
  simp_all only [Site.mk.injEq, and_self]

/-- Each folded position has at most 2u² lifts to upper slots. -/
theorem count19 (n : m + 2 = 128 * u) (h : Nat.Coprime (2 * 43 * 257) u) :
    Fintype.card {e : Edge m // ambiguous e} ≤ 152 * u^2 := by
  have one {k : Code u} {s v : Site m} (p : tag u k s) (q : tag u k v) : s = v :=
    site_eq (p.1.symm.trans q.1) (p.2.1.symm.trans q.2.1) (p.2.2.symm.trans q.2.2)
  have get {s : Site m} (l : gap19 s) : ∃ k, tag u k s := by
    obtain ⟨z, hz⟩ := List.mem_iff_get.mp l
    have w := s.upper
    rw [Fin.lt_def, Fin.val_rev] at w
    exact ⟨(z, ⟨(s.i.val + 1) / 64, by omega⟩, ⟨s.j.val / 64, by omega⟩), hz, rfl, rfl⟩
  have a := count_horizontal (by omega) gap19 (tag u) one get (by
    intro r s v t hr ht e
    obtain rfl := (grid128_only n h hr ht e).1
    rcases narrow (Mask.explicit_bridge h) n ht e with ⟨_, q⟩ | ⟨q, _⟩
    · exact .inr ⟨rfl, q⟩
    exact .inl q)
  simp only [Code, Fintype.card_prod, Fintype.card_fin, show holes19.length = 19 by rfl] at a
  convert a using 1
  ring

/-- Fewer than one location in 215 can have any competing explanation. -/
theorem density19 (n : m + 2 = 128 * u) (h : Nat.Coprime (2 * 43 * 257) u) :
    215 * Fintype.card {e : Edge m // ambiguous e} < Fintype.card (Edge m) := by
  have e : Fintype.card (Edge m) = 2 * ((m + 2) * (m + 1)) := by
    simp only [Edge, Slot, Axis, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    ring
  rw [e]
  by_cases small : u ≤ 1
  · letI : IsEmpty {e : Edge m // ambiguous e} := ⟨by
      rintro ⟨e, f, c, b, y, hc, hb, x, w, ne⟩
      exact ne (through150 (by omega) e f c b y hc hb x w)⟩
    rw [Fintype.card_eq_zero]
    simp
  have a : 3 ≤ u := by
    have o := (Lattice.Mask.explicit_bridge h).odd
    rw [Nat.odd_iff] at o
    omega
  have c := count19 n h
  have z := congrArg (fun x => x * u) n
  conv_rhs => rw [n]
  dsimp only at z
  nlinarith [Nat.mul_le_mul_right u a]

end Fault.Grid.Sieve
