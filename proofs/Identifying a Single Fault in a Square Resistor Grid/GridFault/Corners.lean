import GridFault.Finite.Range
import GridFault.Geometry.Order

/-!
# Identification at each corner of an even grid
-/

noncomputable section

/- Physical recovery for the original probes, with both conductances unknown. -/
namespace Fault.Grid
open Region Risk

variable {m : ℕ} {s : Site m} {e : Edge m} {c d : ℝ} {y : Fin 3 → ℝ}

theorem end_recovery (he : (m + 2) % 2 = 0) (r : Region) (h : EndSite s)
    (hc : Valid c) (hd : Valid d)
    (a : Observes (link m) (tests m) (locate r s) c y)
    (b : Observes (link m) (tests m) e d y) : locate r s = e ∧ c = d := by
  by_cases hm : 2 ≤ m
  · obtain ⟨f, g⟩ := green_exists m
    obtain ⟨z, u, rfl⟩ := every_region (even_off he e)
    obtain ⟨t, ht, same, _, p⟩ := shared_record hc hd a b
    rw [if_neg (show ¬m % 2 = 1 by omega)] at p
    rcases region_pair ht p with ⟨rfl, rfl⟩|⟨q, l⟩
    · exact ⟨rfl, same rfl⟩
    rcases l with rfl|rfl
    · exact ((g.avoid_ends hm q.symm ht p).1 h).elim
    · obtain ⟨w, hw, eq⟩ := Risk.flip (e := locate r s) (f := locate south u) ⟨t, ht, p⟩
      exact ((g.avoid_ends hm q hw eq).2 h).elim
  exact through150 (by omega) _ _ _ _ _ hc hd a b

end Fault.Grid
