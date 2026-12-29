import GridFault.Finite.To120
import GridFault.Finite.To137
import GridFault.Finite.To150
import GridFault.Finite.To95

/-!
# Identification for every side from 2 through 150
-/

namespace Fault.Grid

/-- At each of the first 149 grid sizes the kernel checks identification of
every possible single fault, including every allowed real conductance. -/
theorem through150 {m : ℕ} (h : m + 2 ≤ 150) : Claim m := by
  rcases lt_or_ge (m + 2) 96 with a | a
  · exact Pack.to95 (by omega) a
  rcases lt_or_ge (m + 2) 121 with b | b
  · exact Pack.to120 a b
  rcases lt_or_ge (m + 2) 138 with c | c
  · exact Pack.to137 b c
  exact Pack.to150 c (by omega)

end Fault.Grid
