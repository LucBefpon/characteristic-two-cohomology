import PhaseTwo.OrbitFieldSplitData
import PhaseTwo.OrbitFieldSplitDescent
import PhaseTwo.OrbitFieldSplitRational
import PhaseTwo.OrbitFieldSplitCommon
import PhaseTwo.OrbitFieldSplit
import PhaseTwo.OrbitFieldSplitAbove
import PhaseTwo.OrbitFieldSplitWitness
import PhaseTwo.OrbitFieldSplitBasis
import PhaseTwo.OrbitFieldSplitFinite
import PhaseTwo.OrbitFieldSplitIndependent
import PhaseTwo.OrbitFieldSplitMap
import PhaseTwo.OrbitFieldSplitPair
import PhaseTwo.OrbitFieldSplitReduced
import PhaseTwo.OrbitFieldSplitRestriction
import PhaseTwo.OrbitFieldSplitContract
import PhaseTwo.OrbitFieldSplitTests

open PhaseTwo.OrbitFieldSplit

#check @PhaseTwo.OrbitFieldSplit.IsGeometric
#print axioms PhaseTwo.OrbitFieldSplit.IsGeometric
#check @PhaseTwo.OrbitFieldSplit.Simultaneous
#print axioms PhaseTwo.OrbitFieldSplit.Simultaneous
#check @PhaseTwo.OrbitFieldSplit.Simultaneous.square
#print axioms PhaseTwo.OrbitFieldSplit.Simultaneous.square
#check @PhaseTwo.OrbitFieldSplit.Simultaneous.geometric
#print axioms PhaseTwo.OrbitFieldSplit.Simultaneous.geometric
#check @PhaseTwo.OrbitFieldSplit.via
#print axioms PhaseTwo.OrbitFieldSplit.via
#check @PhaseTwo.OrbitFieldSplit.via_apply
#print axioms PhaseTwo.OrbitFieldSplit.via_apply
#check @PhaseTwo.OrbitFieldSplit.descend
#print axioms PhaseTwo.OrbitFieldSplit.descend
#check @PhaseTwo.OrbitFieldSplit.descend_one
#print axioms PhaseTwo.OrbitFieldSplit.descend_one
#check @PhaseTwo.OrbitFieldSplit.descend_linear
#print axioms PhaseTwo.OrbitFieldSplit.descend_linear
#check @PhaseTwo.OrbitFieldSplit.of_coefficient
#print axioms PhaseTwo.OrbitFieldSplit.of_coefficient
#check @PhaseTwo.OrbitFieldSplit.IsGeometric.rational
#print axioms PhaseTwo.OrbitFieldSplit.IsGeometric.rational
#check @PhaseTwo.OrbitFieldSplit.Simultaneous.rational
#print axioms PhaseTwo.OrbitFieldSplit.Simultaneous.rational
#check @PhaseTwo.OrbitFieldSplit.involution
#print axioms PhaseTwo.OrbitFieldSplit.involution
#check @PhaseTwo.OrbitFieldSplit.common
#print axioms PhaseTwo.OrbitFieldSplit.common
#check @PhaseTwo.OrbitFieldSplit.common_ground
#print axioms PhaseTwo.OrbitFieldSplit.common_ground
#check @PhaseTwo.OrbitFieldSplit.theoremC_splitting
#print axioms PhaseTwo.OrbitFieldSplit.theoremC_splitting
#check @PhaseTwo.OrbitFieldSplit.map_tower
#print axioms PhaseTwo.OrbitFieldSplit.map_tower
#check @PhaseTwo.OrbitFieldSplit.tower_mem
#print axioms PhaseTwo.OrbitFieldSplit.tower_mem
#check @PhaseTwo.OrbitFieldSplit.Simultaneous.above
#print axioms PhaseTwo.OrbitFieldSplit.Simultaneous.above
#check @PhaseTwo.OrbitFieldSplit.orbit_stable
#print axioms PhaseTwo.OrbitFieldSplit.orbit_stable
#check @PhaseTwo.OrbitFieldSplit.Simultaneous.test_above
#print axioms PhaseTwo.OrbitFieldSplit.Simultaneous.test_above
#check @PhaseTwo.OrbitFieldSplit.Simultaneous.test
#print axioms PhaseTwo.OrbitFieldSplit.Simultaneous.test
#check @PhaseTwo.OrbitFieldSplit.square_span
#print axioms PhaseTwo.OrbitFieldSplit.square_span
#check @PhaseTwo.OrbitFieldSplit.square_basis
#print axioms PhaseTwo.OrbitFieldSplit.square_basis
#check @PhaseTwo.OrbitFieldSplit.square_family_finite
#print axioms PhaseTwo.OrbitFieldSplit.square_family_finite
#check @PhaseTwo.OrbitFieldSplit.square_family
#print axioms PhaseTwo.OrbitFieldSplit.square_family
#check @PhaseTwo.OrbitFieldSplit.SquareIndependent
#print axioms PhaseTwo.OrbitFieldSplit.SquareIndependent
#check @PhaseTwo.OrbitFieldSplit.square_independent
#print axioms PhaseTwo.OrbitFieldSplit.square_independent
#check @PhaseTwo.OrbitFieldSplit.SquareIndependent.coordinates
#print axioms PhaseTwo.OrbitFieldSplit.SquareIndependent.coordinates
#check @PhaseTwo.OrbitFieldSplit.SquareIndependent.sum_mem
#print axioms PhaseTwo.OrbitFieldSplit.SquareIndependent.sum_mem
#check @PhaseTwo.OrbitFieldSplit.SquareIndependent.map_comap
#print axioms PhaseTwo.OrbitFieldSplit.SquareIndependent.map_comap
#check @PhaseTwo.OrbitFieldSplit.map_comap
#print axioms PhaseTwo.OrbitFieldSplit.map_comap
#check @PhaseTwo.OrbitFieldSplit.forward_comap_of_independent
#print axioms PhaseTwo.OrbitFieldSplit.forward_comap_of_independent
#check @PhaseTwo.OrbitFieldSplit.backward_comap_of_independent
#print axioms PhaseTwo.OrbitFieldSplit.backward_comap_of_independent
#check @PhaseTwo.OrbitFieldSplit.forward_comap
#print axioms PhaseTwo.OrbitFieldSplit.forward_comap
#check @PhaseTwo.OrbitFieldSplit.backward_comap
#print axioms PhaseTwo.OrbitFieldSplit.backward_comap
#check @PhaseTwo.OrbitFieldSplit.SquareIndependent.radical
#print axioms PhaseTwo.OrbitFieldSplit.SquareIndependent.radical
#check @PhaseTwo.OrbitFieldSplit.SquareIndependent.map_radical
#print axioms PhaseTwo.OrbitFieldSplit.SquareIndependent.map_radical
#check @PhaseTwo.OrbitFieldSplit.SquareIndependent.reduced
#print axioms PhaseTwo.OrbitFieldSplit.SquareIndependent.reduced
#check @PhaseTwo.OrbitFieldSplit.SquareIndependent.tensor
#print axioms PhaseTwo.OrbitFieldSplit.SquareIndependent.tensor
#check @PhaseTwo.OrbitFieldSplit.SquareIndependent.swap
#print axioms PhaseTwo.OrbitFieldSplit.SquareIndependent.swap
#check @PhaseTwo.OrbitFieldSplit.Simultaneous.stable
#print axioms PhaseTwo.OrbitFieldSplit.Simultaneous.stable
#check @PhaseTwo.OrbitFieldSplit.Simultaneous.kernel
#print axioms PhaseTwo.OrbitFieldSplit.Simultaneous.kernel
#check @PhaseTwo.OrbitFieldSplit.Simultaneous.equivariant
#print axioms PhaseTwo.OrbitFieldSplit.Simultaneous.equivariant
#check @PhaseTwo.OrbitFieldSplit.orbitPull
#print axioms PhaseTwo.OrbitFieldSplit.orbitPull
#check @PhaseTwo.OrbitFieldSplit.Simultaneous.contracted_of_reduced
#print axioms PhaseTwo.OrbitFieldSplit.Simultaneous.contracted_of_reduced
#check @PhaseTwo.OrbitFieldSplit.Simultaneous.contracted_of_independent
#print axioms PhaseTwo.OrbitFieldSplit.Simultaneous.contracted_of_independent
#check @PhaseTwo.OrbitFieldSplit.Simultaneous.contracted
#print axioms PhaseTwo.OrbitFieldSplit.Simultaneous.contracted
#check @PhaseTwo.OrbitFieldSplit.Simultaneous.cone_test
#print axioms PhaseTwo.OrbitFieldSplit.Simultaneous.cone_test
#check @PhaseTwo.OrbitFieldSplit.Simultaneous.cone_contracted
#print axioms PhaseTwo.OrbitFieldSplit.Simultaneous.cone_contracted
#check @PhaseTwo.OrbitFieldSplit.Simultaneous.group_test
#print axioms PhaseTwo.OrbitFieldSplit.Simultaneous.group_test
#check @PhaseTwo.OrbitFieldSplit.Simultaneous.group_contracted
#print axioms PhaseTwo.OrbitFieldSplit.Simultaneous.group_contracted
