import PhaseTwo.ABDimensionIntegral
import PhaseTwo.ABDimensionTensor
import PhaseTwo.ABDimensionArbitrary
import PhaseTwo.ABDimensionRings
import PhaseTwo.ABDimensionLinear
import PhaseTwo.ABDimensionDegree
import PhaseTwo.ABDimensionForms
import PhaseTwo.ABDimensionOrder
import PhaseTwo.ABDimensionWeights
import PhaseTwo.ABDimensionAugment
import PhaseTwo.ABDimensionCharacters
import PhaseTwo.ABDimensionHilbert
import PhaseTwo.ABDimensionAll
import PhaseTwo.ABDimensionKernel
import PhaseTwo.ABDimensionRestriction
import PhaseTwo.ABDimensionLevi
import PhaseTwo.ABDimensionUntwist
import PhaseTwo.ABDimensionGeometric

open PhaseTwo.ABDimension

#check @PhaseTwo.ABDimension.lift_chain
#print axioms PhaseTwo.ABDimension.lift_chain
#check @PhaseTwo.ABDimension.integral_dimension
#print axioms PhaseTwo.ABDimension.integral_dimension
#check @PhaseTwo.ABDimension.finite_dimension
#print axioms PhaseTwo.ABDimension.finite_dimension
#check @PhaseTwo.ABDimension.algebraic_dimension
#print axioms PhaseTwo.ABDimension.algebraic_dimension
#check @PhaseTwo.ABDimension.polynomial_dimension
#print axioms PhaseTwo.ABDimension.polynomial_dimension
#check @PhaseTwo.ABDimension.normalized_dimension
#print axioms PhaseTwo.ABDimension.normalized_dimension
#check @PhaseTwo.ABDimension.closed_base_dimension
#print axioms PhaseTwo.ABDimension.closed_base_dimension
#check @PhaseTwo.ABDimension.closed_target_dimension
#print axioms PhaseTwo.ABDimension.closed_target_dimension
#check @PhaseTwo.ABDimension.scalar_dimension
#print axioms PhaseTwo.ABDimension.scalar_dimension
#check @PhaseTwo.ABDimension.tate_scalar
#print axioms PhaseTwo.ABDimension.tate_scalar
#check @PhaseTwo.ABDimension.ext_scalar
#print axioms PhaseTwo.ABDimension.ext_scalar
#check @PhaseTwo.ABDimension.tate_dimension
#print axioms PhaseTwo.ABDimension.tate_dimension
#check @PhaseTwo.ABDimension.ext_dimension
#print axioms PhaseTwo.ABDimension.ext_dimension
#check @PhaseTwo.ABDimension.bar_dimension
#print axioms PhaseTwo.ABDimension.bar_dimension
#check @PhaseTwo.ABDimension.dimension_independent
#print axioms PhaseTwo.ABDimension.dimension_independent
#check @PhaseTwo.ABDimension.injective_subtype
#print axioms PhaseTwo.ABDimension.injective_subtype
#check @PhaseTwo.ABDimension.restrict_base
#print axioms PhaseTwo.ABDimension.restrict_base
#check @PhaseTwo.ABDimension.restrict_base_tmul
#print axioms PhaseTwo.ABDimension.restrict_base_tmul
#check @PhaseTwo.ABDimension.descend_finite
#print axioms PhaseTwo.ABDimension.descend_finite
#check @PhaseTwo.ABDimension.finrank_scalar
#print axioms PhaseTwo.ABDimension.finrank_scalar
#check @PhaseTwo.ABDimension.extend_degree
#print axioms PhaseTwo.ABDimension.extend_degree
#check @PhaseTwo.ABDimension.extend_degree_tmul
#print axioms PhaseTwo.ABDimension.extend_degree_tmul
#check @PhaseTwo.ABDimension.finrank_degree
#print axioms PhaseTwo.ABDimension.finrank_degree
#check @PhaseTwo.ABDimension.finite_of_untwisted
#print axioms PhaseTwo.ABDimension.finite_of_untwisted
#check @PhaseTwo.ABDimension.finite_degree
#print axioms PhaseTwo.ABDimension.finite_degree
#check @PhaseTwo.ABDimension.finrank_geometric
#print axioms PhaseTwo.ABDimension.finrank_geometric
#check @PhaseTwo.ABDimension.barEquiv
#print axioms PhaseTwo.ABDimension.barEquiv
#check @PhaseTwo.ABDimension.tateEquiv
#print axioms PhaseTwo.ABDimension.tateEquiv
#check @PhaseTwo.ABDimension.bar_finite
#print axioms PhaseTwo.ABDimension.bar_finite
#check @PhaseTwo.ABDimension.tate_finite
#print axioms PhaseTwo.ABDimension.tate_finite
#check @PhaseTwo.ABDimension.extend_bar
#print axioms PhaseTwo.ABDimension.extend_bar
#check @PhaseTwo.ABDimension.extend_bar_tmul
#print axioms PhaseTwo.ABDimension.extend_bar_tmul
#check @PhaseTwo.ABDimension.extend_tate
#print axioms PhaseTwo.ABDimension.extend_tate
#check @PhaseTwo.ABDimension.extend_tate_tmul
#print axioms PhaseTwo.ABDimension.extend_tate_tmul
#check @PhaseTwo.ABDimension.higherOrder
#print axioms PhaseTwo.ABDimension.higherOrder
#check @PhaseTwo.ABDimension.orderPiece
#print axioms PhaseTwo.ABDimension.orderPiece
#check @PhaseTwo.ABDimension.symbol
#print axioms PhaseTwo.ABDimension.symbol
#check @PhaseTwo.ABDimension.symbol_surjective
#print axioms PhaseTwo.ABDimension.symbol_surjective
#check @PhaseTwo.ABDimension.symbol_kernel
#print axioms PhaseTwo.ABDimension.symbol_kernel
#check @PhaseTwo.ABDimension.orderEquiv
#print axioms PhaseTwo.ABDimension.orderEquiv
#check @PhaseTwo.ABDimension.order_finite
#print axioms PhaseTwo.ABDimension.order_finite
#check @PhaseTwo.ABDimension.slice
#print axioms PhaseTwo.ABDimension.slice
#check @PhaseTwo.ABDimension.projection_mem
#print axioms PhaseTwo.ABDimension.projection_mem
#check @PhaseTwo.ABDimension.projections
#print axioms PhaseTwo.ABDimension.projections
#check @PhaseTwo.ABDimension.projections_injective
#print axioms PhaseTwo.ABDimension.projections_injective
#check @PhaseTwo.ABDimension.projections_surjective
#print axioms PhaseTwo.ABDimension.projections_surjective
#check @PhaseTwo.ABDimension.weightsEquiv
#print axioms PhaseTwo.ABDimension.weightsEquiv
#check @PhaseTwo.ABDimension.finrank_weights
#print axioms PhaseTwo.ABDimension.finrank_weights
#check @PhaseTwo.ABDimension.augmentation
#print axioms PhaseTwo.ABDimension.augmentation
#check @PhaseTwo.ABDimension.augmentation_eq
#print axioms PhaseTwo.ABDimension.augmentation_eq
#check @PhaseTwo.ABDimension.augmentation_integralChar
#print axioms PhaseTwo.ABDimension.augmentation_integralChar
#check @PhaseTwo.ABDimension.augmentation_integralCharOf
#print axioms PhaseTwo.ABDimension.augmentation_integralCharOf
#check @PhaseTwo.ABDimension.augmentation_extChar
#print axioms PhaseTwo.ABDimension.augmentation_extChar
#check @PhaseTwo.ABDimension.augmentation_nablaChar
#print axioms PhaseTwo.ABDimension.augmentation_nablaChar
#check @PhaseTwo.ABDimension.finrank_sum
#print axioms PhaseTwo.ABDimension.finrank_sum
#check @PhaseTwo.ABDimension.series_closed
#print axioms PhaseTwo.ABDimension.series_closed
#check @PhaseTwo.ABDimension.hilbert
#print axioms PhaseTwo.ABDimension.hilbert
#check @PhaseTwo.ABDimension.coefficient
#print axioms PhaseTwo.ABDimension.coefficient
#check @PhaseTwo.ABDimension.hilbert_scalar
#print axioms PhaseTwo.ABDimension.hilbert_scalar
#check @PhaseTwo.ABDimension.geometric_finite
#print axioms PhaseTwo.ABDimension.geometric_finite
#check @PhaseTwo.ABDimension.geometric_exponent
#print axioms PhaseTwo.ABDimension.geometric_exponent
#check @PhaseTwo.ABDimension.sections
#print axioms PhaseTwo.ABDimension.sections
#check @PhaseTwo.ABDimension.hilbert_series
#print axioms PhaseTwo.ABDimension.hilbert_series
#check @PhaseTwo.ABDimension.hilbert_coefficient
#print axioms PhaseTwo.ABDimension.hilbert_coefficient
#check @PhaseTwo.ABDimension.DegreeFacts
#print axioms PhaseTwo.ABDimension.DegreeFacts
#check @PhaseTwo.ABDimension.degree_facts
#print axioms PhaseTwo.ABDimension.degree_facts
#check @PhaseTwo.ABDimension.DimensionFacts
#print axioms PhaseTwo.ABDimension.DimensionFacts
#check @PhaseTwo.ABDimension.theoremB
#print axioms PhaseTwo.ABDimension.theoremB
#check @PhaseTwo.ABDimension.split_range
#print axioms PhaseTwo.ABDimension.split_range
#check @PhaseTwo.ABDimension.base_kernel
#print axioms PhaseTwo.ABDimension.base_kernel
#check @PhaseTwo.ABDimension.kernel_commutes
#print axioms PhaseTwo.ABDimension.kernel_commutes
#check @PhaseTwo.ABDimension.restriction
#print axioms PhaseTwo.ABDimension.restriction
#check @PhaseTwo.ABDimension.restriction_apply
#print axioms PhaseTwo.ABDimension.restriction_apply
#check @PhaseTwo.ABDimension.ker
#print axioms PhaseTwo.ABDimension.ker
#check @PhaseTwo.ABDimension.finite_submodule
#print axioms PhaseTwo.ABDimension.finite_submodule
#check @PhaseTwo.ABDimension.finite_ker
#print axioms PhaseTwo.ABDimension.finite_ker
#check @PhaseTwo.ABDimension.restriction_natural
#print axioms PhaseTwo.ABDimension.restriction_natural
#check @PhaseTwo.ABDimension.extend_ker
#print axioms PhaseTwo.ABDimension.extend_ker
#check @PhaseTwo.ABDimension.extend_ker_tmul
#print axioms PhaseTwo.ABDimension.extend_ker_tmul
#check @PhaseTwo.ABDimension.finrank_ker
#print axioms PhaseTwo.ABDimension.finrank_ker
#check @PhaseTwo.ABDimension.restriction_surjective
#print axioms PhaseTwo.ABDimension.restriction_surjective
#check @PhaseTwo.ABDimension.rank_surjective
#print axioms PhaseTwo.ABDimension.rank_surjective
#check @PhaseTwo.ABDimension.rank_nullity
#print axioms PhaseTwo.ABDimension.rank_nullity
#check @PhaseTwo.ABDimension.kernelSeries
#print axioms PhaseTwo.ABDimension.kernelSeries
#check @PhaseTwo.ABDimension.kernelSeries_scalar
#print axioms PhaseTwo.ABDimension.kernelSeries_scalar
#check @PhaseTwo.ABDimension.hilbert_levi
#print axioms PhaseTwo.ABDimension.hilbert_levi
#check @PhaseTwo.ABDimension.sections_levi
#print axioms PhaseTwo.ABDimension.sections_levi
#check @PhaseTwo.ABDimension.component
#print axioms PhaseTwo.ABDimension.component
#check @PhaseTwo.ABDimension.twistedComponent
#print axioms PhaseTwo.ABDimension.twistedComponent
#check @PhaseTwo.ABDimension.forget
#print axioms PhaseTwo.ABDimension.forget
#check @PhaseTwo.ABDimension.forget_smul
#print axioms PhaseTwo.ABDimension.forget_smul
#check @PhaseTwo.ABDimension.forget_finrank
#print axioms PhaseTwo.ABDimension.forget_finrank
#check @PhaseTwo.ABDimension.kernel_untwist
#print axioms PhaseTwo.ABDimension.kernel_untwist
#check @PhaseTwo.ABDimension.kernel_untwist_smul
#print axioms PhaseTwo.ABDimension.kernel_untwist_smul
#check @PhaseTwo.ABDimension.finrank_untwisted
#print axioms PhaseTwo.ABDimension.finrank_untwisted
#check @PhaseTwo.ABDimension.geometric_ker
#print axioms PhaseTwo.ABDimension.geometric_ker
