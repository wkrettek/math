import GridFault.Arithmetic.Lifting
import GridFault.Column
import GridFault.Parity.Classification

/-!
# Certified families based at sides 32 and 64

The base checks use a pair of primes for each square. Confinement at
both primes extends each calculation to the stated odd multipliers.
-/

noncomputable section

/- Combine the classification at 2 with the two odd-prime tests. -/
namespace Fault.Grid

open Lattice
variable {m u r P Q : ℕ}

theorem base_criterion (n : m + 2 = (r + 2) * u) (p : 32 ∣ r + 2)
    (orders : ∀ t, EitherPrime P Q t → Gate (r + 2) t u)
    (base : ∀ g : Grid.Field r (r + 1), Green g → Base.Illuminated P Q g) : Claim m :=
  family_from_input n p orders base Arithmetic.Q2.classified

end Fault.Grid

/- The Lean kernel checks every stencil and divisibility. -/
namespace Fault.Lattice.Base.N64

set_option maxRecDepth 100000
set_option maxHeartbeats 50000000

propose_column 64 denom start

theorem exact_grid : grid denom (entry 62 denom start) = true := by decide +kernel

theorem exact_marks : marks 641 158209 denom (entry 62 denom start) = true := by decide +kernel

end Fault.Lattice.Base.N64

/- A four-parameter family of unbounded sizes, with the original fixed three readings. -/
namespace Fault.Lattice

open Arithmetic Finset

open Grid

theorem base_lights (g : Grid.Field 62 63) (h : Green g) : Base.Illuminated 641 158209 g :=
  Base.sound prime641 prime158209 Base.N64.exact_grid Base.N64.exact_marks h

end Fault.Lattice

namespace Fault.Grid
open Lattice
variable {m u : ℕ}

/-- Checking both primes suffices. The number of vertices per side is m+2. -/
theorem even_gate (n : m + 2 = 64 * u) (g : ∀ p, Both p → Gate 64 p u) : Claim m :=
  base_criterion (r := 62) n (by decide) g base_lights

/-- The four exponents may be chosen independently, including zero. -/
theorem four_exponents (a b c d : ℕ) (n : m + 2 = 64 * (19^a * 23^b * 43^c * 17^d)) :
    Claim m := even_gate n (combined a b c d)

end Fault.Grid

namespace Fault.Lattice.Base.N32

set_option maxRecDepth 100000
set_option maxHeartbeats 50000000

propose_column 32 denom start

theorem exact_grid : grid denom (entry 30 denom start) = true := by decide +kernel

theorem exact_marks : marks 193 257 denom (entry 30 denom start) = true := by decide +kernel

end Fault.Lattice.Base.N32

/- A second grid certificate with its own pair of primes. -/
namespace Fault.Lattice

open Arithmetic Finset

theorem prime193 : Nat.Prime 193 := by decide +kernel

theorem prime257 : Nat.Prime 257 := by decide +kernel

theorem smaller_orders (a b c : ℕ) : ∀ p, SmallBoth p → Orders 32 p (19^a * 47^b * 71^c) := by
  have l : 19^a * 47^b * 71^c ∣ 63403^(a + b + c) := by
    rw [pow_add, pow_add]
    exact mul_dvd_mul (mul_dvd_mul (pow_dvd_pow_of_dvd (by decide) _)
      (pow_dvd_pow_of_dvd (by decide) _)) (pow_dvd_pow_of_dvd (by decide) _)
  rintro _ (rfl|rfl)
  · exact orders_family (d := 7245) prime193 (by decide) (by decide) (by decide)
      (Nat.odd_iff.mpr (by decide)) (by decide) (by decide) (by decide +kernel) l
  · exact orders_family (d := 7245) prime257 (by decide) (by decide) (by decide)
      (Nat.odd_iff.mpr (by decide)) (by decide) (by decide) (by decide +kernel) l

open Grid

theorem small_lights (g : Grid.Field 30 31) (h : Green g) : Base.Illuminated 193 257 g :=
  Base.sound prime193 prime257 Base.N32.exact_grid Base.N32.exact_marks h

end Fault.Lattice

namespace Fault.Grid
open Lattice
variable {m u : ℕ}

theorem small_gate (n : m + 2 = 32 * u) (g : ∀ p, SmallBoth p → Gate 32 p u) : Claim m :=
  base_criterion (r := 30) n (by decide) g small_lights

theorem small_exponents (a b c : ℕ) (n : m + 2 = 32 * (19^a * 47^b * 71^c)) :
    Claim m := small_gate n (fun p h => (smaller_orders a b c p h).gate)

end Fault.Grid
