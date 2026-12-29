import GridFault.Finite.Range
import GridFault.Geometry.Order
import GridFault.Parity.Four

/-!
# Depth conditions on surviving pairs

If 8 divides the side, a distinct match requires at least one even cut
two rows or more below the diagonal. The cut is counted from the
nearer side, starting at one.
-/

noncomputable section

namespace Fault.Grid
open Region
variable {m d : ℕ} {s u : Site m} {t : ℝ}

def deepEven (s : Site m) := shortCut s % 2 = 0 ∧ shortCut s + 2 ≤ s.j.val

theorem deep_eight (h : m + 2 = 2 * d) (ha : 4 ∣ d) {r : Region} (hr : r ≠ south)
    (ht : 0 < t) (e : Match3 (locate south s) (locate r u) t) :
    deepEven s ∨ (deepEven u ∧ (r = north → shortCut s + 3 ≤ s.j.val)) := by
  rcases lt_or_ge d 16 with v|v
  · exact ((even_reduction (by omega : (m + 2) % 2 = 0)).mp (through150 (by omega)) r s u t hr ht e).elim
  by_cases a : upperCut s
  · have b : ¬upperCut u := fun w =>
      guarded_exclude h v (.inr ⟨ha, a⟩) (.inr ⟨ha, w⟩) hr ht e
    have p : deepEven u := by unfold deepEven; unfold upperCut at b; omega
    -- A shallower northern wire can be deep even when the southern cut
    -- is odd. In this case the southern wire is deep in position alone.
    exact .inr ⟨p, by
      intro k
      subst r
      obtain ⟨f, g⟩ := green_exists m
      have q := g.along_order ht e
      unfold AlongOrder at q
      unfold deepEven shortCut at p
      unfold upperCut shortCut at a
      simp only [Fin.lt_def, Fin.val_rev, Fin.ext_iff] at q p a
      unfold shortCut
      rw [Fin.val_rev]
      omega⟩
  exact .inl (by unfold deepEven; unfold upperCut at a; omega)

theorem grid8_pending (h : 8 ∣ m + 2) :
    Claim m ↔ ∀ (r : Region) (s u : Site m) (t : ℝ), r ≠ south →
      (deepEven s ∨ (deepEven u ∧ (r = north → shortCut s + 3 ≤ s.j.val))) →
      0 < t → ¬Match3 (locate south s) (locate r u) t := by
  rw [even_reduction (by omega)]
  constructor
  · exact fun a r s u t hr _ ht => a r s u t hr ht
  intro a r s u t hr ht e
  exact a r s u t hr (deep_eight (d := (m + 2) / 2) (by omega) (by omega) hr ht e) ht e

end Fault.Grid
