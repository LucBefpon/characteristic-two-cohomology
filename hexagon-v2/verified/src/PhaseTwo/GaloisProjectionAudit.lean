import PhaseTwo.GaloisProjectionBase
import PhaseTwo.GaloisProjectionDescent
import PhaseTwo.GaloisProjectionSubmodule
import PhaseTwo.GaloisProjectionFixed
import PhaseTwo.GaloisProjectionRange
import PhaseTwo.GaloisProjectionRank
import PhaseTwo.GaloisProjectionEquivariant
import PhaseTwo.GaloisProjectionTrace

open PhaseTwo.GaloisProjection

#check @PhaseTwo.GaloisProjection.coefficient
#print axioms PhaseTwo.GaloisProjection.coefficient
#check @PhaseTwo.GaloisProjection.coefficient_one
#print axioms PhaseTwo.GaloisProjection.coefficient_one
#check @PhaseTwo.GaloisProjection.coefficient_ground
#print axioms PhaseTwo.GaloisProjection.coefficient_ground
#check @PhaseTwo.GaloisProjection.one_injective
#print axioms PhaseTwo.GaloisProjection.one_injective
#check @PhaseTwo.GaloisProjection.base_injective
#print axioms PhaseTwo.GaloisProjection.base_injective
#check @PhaseTwo.GaloisProjection.value
#print axioms PhaseTwo.GaloisProjection.value
#check @PhaseTwo.GaloisProjection.value_tmul
#print axioms PhaseTwo.GaloisProjection.value_tmul
#check @PhaseTwo.GaloisProjection.value_cross
#print axioms PhaseTwo.GaloisProjection.value_cross
#check @PhaseTwo.GaloisProjection.value_action
#print axioms PhaseTwo.GaloisProjection.value_action
#check @PhaseTwo.GaloisProjection.fixed_one
#print axioms PhaseTwo.GaloisProjection.fixed_one
#check @PhaseTwo.GaloisProjection.descend
#print axioms PhaseTwo.GaloisProjection.descend
#check @PhaseTwo.GaloisProjection.descend_one
#print axioms PhaseTwo.GaloisProjection.descend_one
#check @PhaseTwo.GaloisProjection.descend_base
#print axioms PhaseTwo.GaloisProjection.descend_base
#check @PhaseTwo.GaloisProjection.descend_unique
#print axioms PhaseTwo.GaloisProjection.descend_unique
#check @PhaseTwo.GaloisProjection.expansion
#print axioms PhaseTwo.GaloisProjection.expansion
#check @PhaseTwo.GaloisProjection.submodule_iff
#print axioms PhaseTwo.GaloisProjection.submodule_iff
#check @PhaseTwo.GaloisProjection.one_mem
#print axioms PhaseTwo.GaloisProjection.one_mem
#check @PhaseTwo.GaloisProjection.range_base
#print axioms PhaseTwo.GaloisProjection.range_base
#check @PhaseTwo.GaloisProjection.ker_base
#print axioms PhaseTwo.GaloisProjection.ker_base
#check @PhaseTwo.GaloisProjection.tensor_permute
#print axioms PhaseTwo.GaloisProjection.tensor_permute
#check @PhaseTwo.GaloisProjection.commutes
#print axioms PhaseTwo.GaloisProjection.commutes
#check @PhaseTwo.GaloisProjection.ofFixed
#print axioms PhaseTwo.GaloisProjection.ofFixed
#check @PhaseTwo.GaloisProjection.ofFixed_base
#print axioms PhaseTwo.GaloisProjection.ofFixed_base
#check @PhaseTwo.GaloisProjection.ofFixed_one
#print axioms PhaseTwo.GaloisProjection.ofFixed_one
#check @PhaseTwo.GaloisProjection.ofFixed_unique
#print axioms PhaseTwo.GaloisProjection.ofFixed_unique
#check @PhaseTwo.GaloisProjection.ofFixed_idempotent
#print axioms PhaseTwo.GaloisProjection.ofFixed_idempotent
#check @PhaseTwo.GaloisProjection.ofFixed_range
#print axioms PhaseTwo.GaloisProjection.ofFixed_range
#check @PhaseTwo.GaloisProjection.ofFixed_ker
#print axioms PhaseTwo.GaloisProjection.ofFixed_ker
#check @PhaseTwo.GaloisProjection.ofFixed_mem_range
#print axioms PhaseTwo.GaloisProjection.ofFixed_mem_range
#check @PhaseTwo.GaloisProjection.ofFixed_mem_ker
#print axioms PhaseTwo.GaloisProjection.ofFixed_mem_ker
#check @PhaseTwo.GaloisProjection.changeEquiv
#print axioms PhaseTwo.GaloisProjection.changeEquiv
#check @PhaseTwo.GaloisProjection.rangeEquiv
#print axioms PhaseTwo.GaloisProjection.rangeEquiv
#check @PhaseTwo.GaloisProjection.kerEquiv
#print axioms PhaseTwo.GaloisProjection.kerEquiv
#check @PhaseTwo.GaloisProjection.rangeEquiv_tmul
#print axioms PhaseTwo.GaloisProjection.rangeEquiv_tmul
#check @PhaseTwo.GaloisProjection.kerEquiv_tmul
#print axioms PhaseTwo.GaloisProjection.kerEquiv_tmul
#check @PhaseTwo.GaloisProjection.ofFixed_preserves
#print axioms PhaseTwo.GaloisProjection.ofFixed_preserves
#check @PhaseTwo.GaloisProjection.ofFixed_rank
#print axioms PhaseTwo.GaloisProjection.ofFixed_rank
#check @PhaseTwo.GaloisProjection.ofFixed_ker_rank
#print axioms PhaseTwo.GaloisProjection.ofFixed_ker_rank
#check @PhaseTwo.GaloisProjection.ofFixed_finrank
#print axioms PhaseTwo.GaloisProjection.ofFixed_finrank
#check @PhaseTwo.GaloisProjection.ofFixed_ker_finrank
#print axioms PhaseTwo.GaloisProjection.ofFixed_ker_finrank
#check @PhaseTwo.GaloisProjection.ofFixed_finite
#print axioms PhaseTwo.GaloisProjection.ofFixed_finite
#check @PhaseTwo.GaloisProjection.ofFixed_ker_finite
#print axioms PhaseTwo.GaloisProjection.ofFixed_ker_finite
#check @PhaseTwo.GaloisProjection.reflect_equivariant
#print axioms PhaseTwo.GaloisProjection.reflect_equivariant
#check @PhaseTwo.GaloisProjection.ofFixed_equivariant
#print axioms PhaseTwo.GaloisProjection.ofFixed_equivariant
#check @PhaseTwo.GaloisProjection.ofFixed_stable
#print axioms PhaseTwo.GaloisProjection.ofFixed_stable
#check @PhaseTwo.GaloisProjection.underlying
#print axioms PhaseTwo.GaloisProjection.underlying
#check @PhaseTwo.GaloisProjection.mem_underlying
#print axioms PhaseTwo.GaloisProjection.mem_underlying
#check @PhaseTwo.GaloisProjection.underlying_base
#print axioms PhaseTwo.GaloisProjection.underlying_base
#check @PhaseTwo.GaloisProjection.trace_vector
#print axioms PhaseTwo.GaloisProjection.trace_vector
#check @PhaseTwo.GaloisProjection.slice_trace
#print axioms PhaseTwo.GaloisProjection.slice_trace
#check @PhaseTwo.GaloisProjection.stable_base
#print axioms PhaseTwo.GaloisProjection.stable_base
