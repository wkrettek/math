import GridFault

/-!
Run `lake env lean Audit.lean` after `lake build`.
The final two declarations are reductions. Their types display the remaining hypotheses.
-/

open Fault Fault.Grid

#print Valid
#print Identifies
#print tests
#print Claim
#print Covered
#print EvenCandidate
#print OddCandidate
#print EvenGoal
#print OddGoal
#check every_fault_measurable
#check Covered.recovers
#check all_sizes_iff
#check of_distinct_ratios

-- The end of the finite range and a square using both 3 and 19.
example : Claim (150 - 2) := through150 (by decide)
example : Claim (7296 - 2) := Covered.recovers (.joint 1 0 0 1)

#print axioms every_fault_measurable
#print axioms criterion
#print axioms two_known
#print axioms minimum_terminals
#print axioms four_even
#print axioms five_all
#print axioms Sieve.at_most_two
#print axioms through150
#print axioms Covered.recovers
#print axioms grid128_joint
#print axioms grid128_beyond
#print axioms grid128_extra_five
#print axioms grid128_range
#print axioms grid128_infinite
#print axioms Risk.half
#print axioms Risk.tenth
#print axioms Risk.density32
#print axioms Sieve.density19
#print axioms Sieve.vertical
#print axioms vertical_known
#print axioms track_unique
#print axioms even_peak
#print axioms odd_ed
#print axioms odd_total
#print axioms all_sizes_iff
#print axioms of_distinct_ratios
