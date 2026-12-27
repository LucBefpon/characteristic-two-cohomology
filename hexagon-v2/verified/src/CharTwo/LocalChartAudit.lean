import CharTwo.LocalCommuting
import CharTwo.LocalNilOrbit

/-! Kernel dependency audit for the Borel family and the nilradical. -/

open CharTwo CharTwo.Local CharTwo.AffineGroup CharTwo.AffineGroup.Flag
open CharTwo.AffineGroup.Flag.Data

#print axioms OffOrigin.nil_length
#print axioms OffOrigin.eval_high
#print axioms Offzero.orbit_kernel
#print axioms Offzero.orbit_high
#print axioms Contracts.unipotent
#print axioms RootGroups.chart
#print axioms RootGroups.offzero
#print axioms Parameter.term_weight
#print axioms Parameter.term_one
#print axioms Parameter.degenerate
#print axioms Root.plus_vector
#print axioms Grade.one
#print axioms Grade.lower_injective
#print axioms Grade.top_detect
#print axioms Grade.low_compare
#print axioms Grade.perp_preserves
#print axioms Grade.step
#print axioms RootGroups.separate_of_nonzero
#print axioms RootGroups.separate
#print axioms RootGroups.commuting_cascade
