import PhaseTwo.Smoke
import PhaseTwo.Average
import PhaseTwo.Defect
import PhaseTwo.Leading
import PhaseTwo.Descent
import PhaseTwo.RigidTangent
import PhaseTwo.RigidLift
import PhaseTwo.RigidWeights
import PhaseTwo.RigidPath
import PhaseTwo.Rigid
import PhaseTwo.Splitting
import PhaseTwo.ClausesCentral
import PhaseTwo.ClausesRegular
import PhaseTwo.AB
import PhaseTwo.TraceJets
import PhaseTwo.TraceProduct
import PhaseTwo.TraceCyclic
import PhaseTwo.TraceInvariant
import PhaseTwo.TraceFactor
import PhaseTwo.DefectGoodProjection
import PhaseTwo.DefectGoodOperators
import PhaseTwo.DefectGoodTorus
import PhaseTwo.DefectGoodRoots
import PhaseTwo.DefectGoodFixed
import PhaseTwo.DefectGoodSquare
import PhaseTwo.TraceOrbit
import PhaseTwo.TraceMinor
import PhaseTwo.TracePair
import PhaseTwo.TraceGallery
import PhaseTwo.TraceCancellation
import PhaseTwo.TraceStable
import PhaseTwo.TraceNormalize
import PhaseTwo.TraceConstruction
import PhaseTwo.CCommon

/-! Explicit types and axiom reports for every public declaration. -/
#check @PhaseTwo.retractOnBase
#print axioms PhaseTwo.retractOnBase
#check @PhaseTwo.linearExtension
#print axioms PhaseTwo.linearExtension
#check @PhaseTwo.linearExtension_base
#print axioms PhaseTwo.linearExtension_base
#check @PhaseTwo.part_linearExtension
#print axioms PhaseTwo.part_linearExtension
#check @PhaseTwo.average
#print axioms PhaseTwo.average
#check @PhaseTwo.average_base
#print axioms PhaseTwo.average_base
#check @PhaseTwo.retract_difference
#print axioms PhaseTwo.retract_difference
#check @PhaseTwo.raiseDual
#print axioms PhaseTwo.raiseDual
#check @PhaseTwo.lower_raise
#print axioms PhaseTwo.lower_raise
#check @PhaseTwo.action_raise
#print axioms PhaseTwo.action_raise
#check @PhaseTwo.part_raise
#print axioms PhaseTwo.part_raise
#check @PhaseTwo.linearExtension_action
#print axioms PhaseTwo.linearExtension_action
#check @PhaseTwo.average_action
#print axioms PhaseTwo.average_action
#check @PhaseTwo.leibnizError
#print axioms PhaseTwo.leibnizError
#check @PhaseTwo.leibnizError_comm
#print axioms PhaseTwo.leibnizError_comm
#check @PhaseTwo.error_span
#print axioms PhaseTwo.error_span
#check @PhaseTwo.difference
#print axioms PhaseTwo.difference
#check @PhaseTwo.difference_apply
#print axioms PhaseTwo.difference_apply
#check @PhaseTwo.difference_base
#print axioms PhaseTwo.difference_base
#check @PhaseTwo.difference_mem
#print axioms PhaseTwo.difference_mem
#check @PhaseTwo.error_formula
#print axioms PhaseTwo.error_formula
#check @PhaseTwo.error_mem
#print axioms PhaseTwo.error_mem
#check @PhaseTwo.image_of_difference_zero
#print axioms PhaseTwo.image_of_difference_zero
#check @PhaseTwo.componentValue
#print axioms PhaseTwo.componentValue
#check @PhaseTwo.componentValue_sum
#print axioms PhaseTwo.componentValue_sum
#check @PhaseTwo.component
#print axioms PhaseTwo.component
#check @PhaseTwo.component_on
#print axioms PhaseTwo.component_on
#check @PhaseTwo.proj_mul_hom
#print axioms PhaseTwo.proj_mul_hom
#check @PhaseTwo.graded_leibniz
#print axioms PhaseTwo.graded_leibniz
#check @PhaseTwo.proj_of_degree
#print axioms PhaseTwo.proj_of_degree
#check @PhaseTwo.degree_mul
#print axioms PhaseTwo.degree_mul
#check @PhaseTwo.degree_action
#print axioms PhaseTwo.degree_action
#check @PhaseTwo.proj_action
#print axioms PhaseTwo.proj_action
#check @PhaseTwo.NoRaising
#print axioms PhaseTwo.NoRaising
#check @PhaseTwo.homogeneous_test
#print axioms PhaseTwo.homogeneous_test
#check @PhaseTwo.component_equivariant
#print axioms PhaseTwo.component_equivariant
#check @PhaseTwo.leibniz_of_pure
#print axioms PhaseTwo.leibniz_of_pure
#check @PhaseTwo.component_leibniz
#print axioms PhaseTwo.component_leibniz
#check @PhaseTwo.Raises
#print axioms PhaseTwo.Raises
#check @PhaseTwo.zero_of_approximate
#print axioms PhaseTwo.zero_of_approximate
#check @PhaseTwo.lift_order
#print axioms PhaseTwo.lift_order
#check @PhaseTwo.order_difference
#print axioms PhaseTwo.order_difference
#check @PhaseTwo.degree_span
#print axioms PhaseTwo.degree_span
#check @PhaseTwo.degree_scalar
#print axioms PhaseTwo.degree_scalar
#check @PhaseTwo.symbol_approximation
#print axioms PhaseTwo.symbol_approximation
#check @PhaseTwo.initial_raise
#print axioms PhaseTwo.initial_raise
#check @PhaseTwo.quadratic_raise
#print axioms PhaseTwo.quadratic_raise
#check @PhaseTwo.difference_equivariant
#print axioms PhaseTwo.difference_equivariant
#check @PhaseTwo.descend_of_noRaising
#print axioms PhaseTwo.descend_of_noRaising
#check @PhaseTwo.splitting_of_geometric_rigidity
#print axioms PhaseTwo.splitting_of_geometric_rigidity
#check @PhaseTwo.Rigid.root
#print axioms PhaseTwo.Rigid.root
#check @PhaseTwo.Rigid.root_sq
#print axioms PhaseTwo.Rigid.root_sq
#check @PhaseTwo.Rigid.root_injective
#print axioms PhaseTwo.Rigid.root_injective
#check @PhaseTwo.Rigid.root_all
#print axioms PhaseTwo.Rigid.root_all
#check @PhaseTwo.Rigid.tangent_lift
#print axioms PhaseTwo.Rigid.tangent_lift
#check @PhaseTwo.Rigid.untwistEnd
#print axioms PhaseTwo.Rigid.untwistEnd
#check @PhaseTwo.Rigid.derivation_lift
#print axioms PhaseTwo.Rigid.derivation_lift
#check @PhaseTwo.Rigid.atX
#print axioms PhaseTwo.Rigid.atX
#check @PhaseTwo.Rigid.Lifts
#print axioms PhaseTwo.Rigid.Lifts
#check @PhaseTwo.Rigid.atX_left
#print axioms PhaseTwo.Rigid.atX_left
#check @PhaseTwo.Rigid.atX_right
#print axioms PhaseTwo.Rigid.atX_right
#check @PhaseTwo.Rigid.atX_degree
#print axioms PhaseTwo.Rigid.atX_degree
#check @PhaseTwo.Rigid.exists_lift
#print axioms PhaseTwo.Rigid.exists_lift
#check @PhaseTwo.Rigid.Lifts.stabilizer
#print axioms PhaseTwo.Rigid.Lifts.stabilizer
#check @PhaseTwo.Rigid.Lifts.scales
#print axioms PhaseTwo.Rigid.Lifts.scales
#check @PhaseTwo.Rigid.Lifts.bracket_eq
#print axioms PhaseTwo.Rigid.Lifts.bracket_eq
#check @PhaseTwo.Rigid.Lifts.bracket_fixed
#print axioms PhaseTwo.Rigid.Lifts.bracket_fixed
#check @PhaseTwo.Rigid.Supported
#print axioms PhaseTwo.Rigid.Supported
#check @PhaseTwo.Rigid.Supported.scales
#print axioms PhaseTwo.Rigid.Supported.scales
#check @PhaseTwo.Rigid.Supported.negative
#print axioms PhaseTwo.Rigid.Supported.negative
#check @PhaseTwo.Rigid.torus_restriction
#print axioms PhaseTwo.Rigid.torus_restriction
#check @PhaseTwo.Rigid.separate_degrees
#print axioms PhaseTwo.Rigid.separate_degrees
#check @PhaseTwo.Rigid.separating_torus
#print axioms PhaseTwo.Rigid.separating_torus
#check @PhaseTwo.Rigid.supported_lift
#print axioms PhaseTwo.Rigid.supported_lift
#check @PhaseTwo.Rigid.bracket_zero
#print axioms PhaseTwo.Rigid.bracket_zero
#check @PhaseTwo.Rigid.parameter_linear
#print axioms PhaseTwo.Rigid.parameter_linear
#check @PhaseTwo.Rigid.Integrates
#print axioms PhaseTwo.Rigid.Integrates
#check @PhaseTwo.Rigid.integrates_zero
#print axioms PhaseTwo.Rigid.integrates_zero
#check @PhaseTwo.Rigid.Integrates.add_parameter
#print axioms PhaseTwo.Rigid.Integrates.add_parameter
#check @PhaseTwo.Rigid.Supported.integrates
#print axioms PhaseTwo.Rigid.Supported.integrates
#check @PhaseTwo.Rigid.Integrates.stabilizer_path
#print axioms PhaseTwo.Rigid.Integrates.stabilizer_path
#check @PhaseTwo.Rigid.path_kills
#print axioms PhaseTwo.Rigid.path_kills
#check @PhaseTwo.positive_equivariant_derivation_zero
#print axioms PhaseTwo.positive_equivariant_derivation_zero
#check @PhaseTwo.theoremA_splitting
#print axioms PhaseTwo.theoremA_splitting
#check @PhaseTwo.splitting
#print axioms PhaseTwo.splitting
#check @PhaseTwo.splitting_spec
#print axioms PhaseTwo.splitting_spec
#check @PhaseTwo.splitting_perfect
#print axioms PhaseTwo.splitting_perfect
#check @PhaseTwo.splitting_closed
#print axioms PhaseTwo.splitting_closed
#check @PhaseTwo.splitting_field
#print axioms PhaseTwo.splitting_field
#check @PhaseTwo.splitting_scalar
#print axioms PhaseTwo.splitting_scalar
#check @PhaseTwo.constantRees
#print axioms PhaseTwo.constantRees
#check @PhaseTwo.Clauses.faithfulBaseChange
#print axioms PhaseTwo.Clauses.faithfulBaseChange
#check @PhaseTwo.Clauses.faithfulOfEquiv
#print axioms PhaseTwo.Clauses.faithfulOfEquiv
#check @PhaseTwo.Clauses.coordinateBaseChange
#print axioms PhaseTwo.Clauses.coordinateBaseChange
#check @PhaseTwo.Clauses.centralIsogeny_scalarExtension
#print axioms PhaseTwo.Clauses.centralIsogeny_scalarExtension
#check @PhaseTwo.Clauses.tightClosure
#print axioms PhaseTwo.Clauses.tightClosure
#check @PhaseTwo.Clauses.TightRegular
#print axioms PhaseTwo.Clauses.TightRegular
#check @PhaseTwo.Clauses.avoidsMinimalPrimes_iff
#print axioms PhaseTwo.Clauses.avoidsMinimalPrimes_iff
#check @PhaseTwo.Clauses.splittingAbove
#print axioms PhaseTwo.Clauses.splittingAbove
#check @PhaseTwo.Clauses.tightRegular_of_splittingDomain
#print axioms PhaseTwo.Clauses.tightRegular_of_splittingDomain
#check @PhaseTwo.Clauses.theoremA_tightRegular
#print axioms PhaseTwo.Clauses.theoremA_tightRegular
#check @PhaseTwo.theoremA
#print axioms PhaseTwo.theoremA
#check @PhaseTwo.theoremA_central
#print axioms PhaseTwo.theoremA_central
#check @PhaseTwo.splitting_levi
#print axioms PhaseTwo.splitting_levi
#check @PhaseTwo.theoremA_levi
#print axioms PhaseTwo.theoremA_levi
#check @PhaseTwo.theoremB
#print axioms PhaseTwo.theoremB
#check @PhaseTwo.Trace.second_mul
#print axioms PhaseTwo.Trace.second_mul
#check @PhaseTwo.Trace.first_mul
#print axioms PhaseTwo.Trace.first_mul
#check @PhaseTwo.Trace.const_term
#print axioms PhaseTwo.Trace.const_term
#check @PhaseTwo.Trace.coeff_square
#print axioms PhaseTwo.Trace.coeff_square
#check @PhaseTwo.Trace.conjugate_second
#print axioms PhaseTwo.Trace.conjugate_second
#check @PhaseTwo.Trace.RootValue
#print axioms PhaseTwo.Trace.RootValue
#check @PhaseTwo.Trace.RootValue.derivative
#print axioms PhaseTwo.Trace.RootValue.derivative
#check @PhaseTwo.Trace.borel
#print axioms PhaseTwo.Trace.borel
#check @PhaseTwo.Trace.borel_apply
#print axioms PhaseTwo.Trace.borel_apply
#check @PhaseTwo.Trace.borel_semi
#print axioms PhaseTwo.Trace.borel_semi
#check @PhaseTwo.Trace.borel_stable
#print axioms PhaseTwo.Trace.borel_stable
#check @PhaseTwo.Trace.borel_torus
#print axioms PhaseTwo.Trace.borel_torus
#check @PhaseTwo.Trace.borel_positive
#print axioms PhaseTwo.Trace.borel_positive
#check @PhaseTwo.Trace.borel_zero_weight
#print axioms PhaseTwo.Trace.borel_zero_weight
#check @PhaseTwo.Trace.Generator
#print axioms PhaseTwo.Trace.Generator
#check @PhaseTwo.Trace.Generator.ext
#print axioms PhaseTwo.Trace.Generator.ext
#check @PhaseTwo.Trace.Generator.zero
#print axioms PhaseTwo.Trace.Generator.zero
#check @PhaseTwo.Trace.one_step
#print axioms PhaseTwo.Trace.one_step
#check @PhaseTwo.Trace.relative
#print axioms PhaseTwo.Trace.relative
#check @PhaseTwo.Trace.normalized
#print axioms PhaseTwo.Trace.normalized
#check @PhaseTwo.Trace.cup
#print axioms PhaseTwo.Trace.cup
#check @PhaseTwo.Trace.change_ring
#print axioms PhaseTwo.Trace.change_ring
#check @PhaseTwo.Trace.fixed
#print axioms PhaseTwo.Trace.fixed
#check @PhaseTwo.Trace.no_zero_constant
#print axioms PhaseTwo.Trace.no_zero_constant
#check @PhaseTwo.Trace.cone_unit
#print axioms PhaseTwo.Trace.cone_unit
#check @PhaseTwo.Trace.cup_unit
#print axioms PhaseTwo.Trace.cup_unit
#check @PhaseTwo.Trace.invariant_cup
#print axioms PhaseTwo.Trace.invariant_cup
#check @PhaseTwo.Trace.squareMap
#print axioms PhaseTwo.Trace.squareMap
#check @PhaseTwo.Trace.kills_lie
#print axioms PhaseTwo.Trace.kills_lie
#check @PhaseTwo.Trace.factor
#print axioms PhaseTwo.Trace.factor
#check @PhaseTwo.DefectGood.Eigen
#print axioms PhaseTwo.DefectGood.Eigen
#check @PhaseTwo.DefectGood.Diagonal
#print axioms PhaseTwo.DefectGood.Diagonal
#check @PhaseTwo.DefectGood.Diagonal.elementary
#print axioms PhaseTwo.DefectGood.Diagonal.elementary
#check @PhaseTwo.DefectGood.Diagonal.extract
#print axioms PhaseTwo.DefectGood.Diagonal.extract
#check @PhaseTwo.DefectGood.Diagonal.elementary_eigen
#print axioms PhaseTwo.DefectGood.Diagonal.elementary_eigen
#check @PhaseTwo.DefectGood.Diagonal.extract_scalar
#print axioms PhaseTwo.DefectGood.Diagonal.extract_scalar
#check @PhaseTwo.DefectGood.Diagonal.extract_same
#print axioms PhaseTwo.DefectGood.Diagonal.extract_same
#check @PhaseTwo.DefectGood.Diagonal.extract_other
#print axioms PhaseTwo.DefectGood.Diagonal.extract_other
#check @PhaseTwo.DefectGood.Diagonal.extract_mem
#print axioms PhaseTwo.DefectGood.Diagonal.extract_mem
#check @PhaseTwo.DefectGood.Diagonal.support
#print axioms PhaseTwo.DefectGood.Diagonal.support
#check @PhaseTwo.DefectGood.Diagonal.components
#print axioms PhaseTwo.DefectGood.Diagonal.components
#check @PhaseTwo.DefectGood.Diagonal.weight
#print axioms PhaseTwo.DefectGood.Diagonal.weight
#check @PhaseTwo.DefectGood.Diagonal.zero_outside
#print axioms PhaseTwo.DefectGood.Diagonal.zero_outside
#check @PhaseTwo.DefectGood.Diagonal.total
#print axioms PhaseTwo.DefectGood.Diagonal.total
#check @PhaseTwo.DefectGood.Diagonal.extract_eq
#print axioms PhaseTwo.DefectGood.Diagonal.extract_eq
#check @PhaseTwo.DefectGood.Diagonal.proj
#print axioms PhaseTwo.DefectGood.Diagonal.proj
#check @PhaseTwo.DefectGood.Diagonal.weight_proj
#print axioms PhaseTwo.DefectGood.Diagonal.weight_proj
#check @PhaseTwo.DefectGood.Diagonal.sum_proj
#print axioms PhaseTwo.DefectGood.Diagonal.sum_proj
#check @PhaseTwo.DefectGood.Diagonal.proj_mem
#print axioms PhaseTwo.DefectGood.Diagonal.proj_mem
#check @PhaseTwo.DefectGood.Diagonal.proj_same
#print axioms PhaseTwo.DefectGood.Diagonal.proj_same
#check @PhaseTwo.DefectGood.Diagonal.proj_other
#print axioms PhaseTwo.DefectGood.Diagonal.proj_other
#check @PhaseTwo.DefectGood.Diagonal.shift
#print axioms PhaseTwo.DefectGood.Diagonal.shift
#check @PhaseTwo.DefectGood.Diagonal.commute
#print axioms PhaseTwo.DefectGood.Diagonal.commute
#check @PhaseTwo.DefectGood.Diagonal.apply_operator
#print axioms PhaseTwo.DefectGood.Diagonal.apply_operator
#check @PhaseTwo.DefectGood.Diagonal.fiber
#print axioms PhaseTwo.DefectGood.Diagonal.fiber
#check @PhaseTwo.DefectGood.Diagonal.proj_mem_fiber
#print axioms PhaseTwo.DefectGood.Diagonal.proj_mem_fiber
#check @PhaseTwo.DefectGood.Diagonal.mem_fiber
#print axioms PhaseTwo.DefectGood.Diagonal.mem_fiber
#check @PhaseTwo.DefectGood.Diagonal.stableAt
#print axioms PhaseTwo.DefectGood.Diagonal.stableAt
#check @PhaseTwo.DefectGood.Diagonal.stable_operator
#print axioms PhaseTwo.DefectGood.Diagonal.stable_operator
#check @PhaseTwo.DefectGood.Diagonal.stable_shift
#print axioms PhaseTwo.DefectGood.Diagonal.stable_shift
#check @PhaseTwo.DefectGood.Diagonal.stable_shift_zero
#print axioms PhaseTwo.DefectGood.Diagonal.stable_shift_zero
#check @PhaseTwo.DefectGood.Diagonal.stable_fiber
#print axioms PhaseTwo.DefectGood.Diagonal.stable_fiber
#check @PhaseTwo.DefectGood.Diagonal.fixed_proj_zero
#print axioms PhaseTwo.DefectGood.Diagonal.fixed_proj_zero
#check @PhaseTwo.DefectGood.toralFixed
#print axioms PhaseTwo.DefectGood.toralFixed
#check @PhaseTwo.DefectGood.toralOp
#print axioms PhaseTwo.DefectGood.toralOp
#check @PhaseTwo.DefectGood.toralWeight
#print axioms PhaseTwo.DefectGood.toralWeight
#check @PhaseTwo.DefectGood.toralDiagonal
#print axioms PhaseTwo.DefectGood.toralDiagonal
#check @PhaseTwo.DefectGood.pair_shift
#print axioms PhaseTwo.DefectGood.pair_shift
#check @PhaseTwo.DefectGood.field_kill_velocity
#print axioms PhaseTwo.DefectGood.field_kill_velocity
#check @PhaseTwo.DefectGood.parameter_velocity
#print axioms PhaseTwo.DefectGood.parameter_velocity
#check @PhaseTwo.DefectGood.RightFixed
#print axioms PhaseTwo.DefectGood.RightFixed
#check @PhaseTwo.DefectGood.velocity_fixed
#print axioms PhaseTwo.DefectGood.velocity_fixed
#check @PhaseTwo.DefectGood.q_velocity
#print axioms PhaseTwo.DefectGood.q_velocity
#check @PhaseTwo.DefectGood.coroot_fixed
#print axioms PhaseTwo.DefectGood.coroot_fixed
#check @PhaseTwo.DefectGood.opposite_stable
#print axioms PhaseTwo.DefectGood.opposite_stable
#check @PhaseTwo.DefectGood.exchanged_stable
#print axioms PhaseTwo.DefectGood.exchanged_stable
#check @PhaseTwo.DefectGood.paired_stable
#print axioms PhaseTwo.DefectGood.paired_stable
#check @PhaseTwo.DefectGood.weightProj_longest
#print axioms PhaseTwo.DefectGood.weightProj_longest
#check @PhaseTwo.DefectGood.fixed_toral_of_no_positive
#print axioms PhaseTwo.DefectGood.fixed_toral_of_no_positive
#check @PhaseTwo.DefectGood.fixed_mem
#print axioms PhaseTwo.DefectGood.fixed_mem
#check @PhaseTwo.DefectGood.stable_of_fixed
#print axioms PhaseTwo.DefectGood.stable_of_fixed
#check @PhaseTwo.DefectGood.proj_fixed
#print axioms PhaseTwo.DefectGood.proj_fixed
#check @PhaseTwo.DefectGood.centralizer_iff
#print axioms PhaseTwo.DefectGood.centralizer_iff
#check @PhaseTwo.DefectGood.left_detect
#print axioms PhaseTwo.DefectGood.left_detect
#check @PhaseTwo.DefectGood.borel_in_span
#print axioms PhaseTwo.DefectGood.borel_in_span
#check @PhaseTwo.DefectGood.centralizer_borel_span
#print axioms PhaseTwo.DefectGood.centralizer_borel_span
#check @PhaseTwo.DefectGood.exists_left_square
#print axioms PhaseTwo.DefectGood.exists_left_square
#check @PhaseTwo.Trace.LeftFixed
#print axioms PhaseTwo.Trace.LeftFixed
#check @PhaseTwo.Trace.Chart
#print axioms PhaseTwo.Trace.Chart
#check @PhaseTwo.Trace.Chart.fixed
#print axioms PhaseTwo.Trace.Chart.fixed
#check @PhaseTwo.Trace.Chart.deriv
#print axioms PhaseTwo.Trace.Chart.deriv
#check @PhaseTwo.Trace.Chart.preserve
#print axioms PhaseTwo.Trace.Chart.preserve
#check @PhaseTwo.Trace.Chart.operator
#print axioms PhaseTwo.Trace.Chart.operator
#check @PhaseTwo.Trace.Chart.square
#print axioms PhaseTwo.Trace.Chart.square
#check @PhaseTwo.Trace.Chart.decompose
#print axioms PhaseTwo.Trace.Chart.decompose
#check @PhaseTwo.Trace.tate_chart
#print axioms PhaseTwo.Trace.tate_chart
#check @PhaseTwo.Trace.invariant_tate
#print axioms PhaseTwo.Trace.invariant_tate
#check @PhaseTwo.Trace.Upper
#print axioms PhaseTwo.Trace.Upper
#check @PhaseTwo.Trace.RootConstant
#print axioms PhaseTwo.Trace.RootConstant
#check @PhaseTwo.Trace.RootConstant.longest
#print axioms PhaseTwo.Trace.RootConstant.longest
#check @PhaseTwo.Trace.rootValue_exists
#print axioms PhaseTwo.Trace.rootValue_exists
#check @PhaseTwo.Trace.RootValue.translated
#print axioms PhaseTwo.Trace.RootValue.translated
#check @PhaseTwo.Trace.RootValue.constant
#print axioms PhaseTwo.Trace.RootValue.constant
#check @PhaseTwo.Trace.principal_constant
#print axioms PhaseTwo.Trace.principal_constant
#check @PhaseTwo.Trace.exists_upper
#print axioms PhaseTwo.Trace.exists_upper
#check @PhaseTwo.Trace.eigen_mul
#print axioms PhaseTwo.Trace.eigen_mul
#check @PhaseTwo.Trace.longest_eigen
#print axioms PhaseTwo.Trace.longest_eigen
#check @PhaseTwo.Trace.longest_mem
#print axioms PhaseTwo.Trace.longest_mem
#check @PhaseTwo.Trace.torus_root
#print axioms PhaseTwo.Trace.torus_root
#check @PhaseTwo.Trace.translate_ne
#print axioms PhaseTwo.Trace.translate_ne
#check @PhaseTwo.Trace.top_proj
#print axioms PhaseTwo.Trace.top_proj
#check @PhaseTwo.Trace.top_translate
#print axioms PhaseTwo.Trace.top_translate
#check @PhaseTwo.Trace.gallery_product
#print axioms PhaseTwo.Trace.gallery_product
#check @PhaseTwo.Trace.cancel_eigen
#print axioms PhaseTwo.Trace.cancel_eigen
#check @PhaseTwo.Trace.gallery
#print axioms PhaseTwo.Trace.gallery
#check @PhaseTwo.Trace.power_inclusion
#print axioms PhaseTwo.Trace.power_inclusion
#check @PhaseTwo.Trace.extend_power
#print axioms PhaseTwo.Trace.extend_power
#check @PhaseTwo.Trace.sup_power
#print axioms PhaseTwo.Trace.sup_power
#check @PhaseTwo.Trace.finite_power
#print axioms PhaseTwo.Trace.finite_power
#check @PhaseTwo.Trace.cancel_at
#print axioms PhaseTwo.Trace.cancel_at
#check @PhaseTwo.Trace.cancel_ideal
#print axioms PhaseTwo.Trace.cancel_ideal
#check @PhaseTwo.Trace.Common
#print axioms PhaseTwo.Trace.Common
#check @PhaseTwo.Trace.squareSpace
#print axioms PhaseTwo.Trace.squareSpace
#check @PhaseTwo.Trace.squareSpace_stable
#print axioms PhaseTwo.Trace.squareSpace_stable
#check @PhaseTwo.Trace.compatible
#print axioms PhaseTwo.Trace.compatible
#check @PhaseTwo.Trace.Chart.common
#print axioms PhaseTwo.Trace.Chart.common
#check @PhaseTwo.Trace.upper_factor
#print axioms PhaseTwo.Trace.upper_factor
#check @PhaseTwo.Trace.fixed_scalar
#print axioms PhaseTwo.Trace.fixed_scalar
#check @PhaseTwo.Trace.Chart.normalize
#print axioms PhaseTwo.Trace.Chart.normalize
#check @PhaseTwo.Trace.rescale
#print axioms PhaseTwo.Trace.rescale
#check @PhaseTwo.Trace.Chart.construct
#print axioms PhaseTwo.Trace.Chart.construct
#check @PhaseTwo.Trace.finite_untwist_tate
#print axioms PhaseTwo.Trace.finite_untwist_tate
#check @PhaseTwo.Trace.untwisted
#print axioms PhaseTwo.Trace.untwisted
#check @PhaseTwo.RestrictionSplitting
#print axioms PhaseTwo.RestrictionSplitting
#check @PhaseTwo.RestrictionSplitting.kernel
#print axioms PhaseTwo.RestrictionSplitting.kernel
#check @PhaseTwo.Trace.Common.transfer
#print axioms PhaseTwo.Trace.Common.transfer
#check @PhaseTwo.coneEvalLie
#print axioms PhaseTwo.coneEvalLie
#check @PhaseTwo.groupEvalLie
#print axioms PhaseTwo.groupEvalLie
#check @PhaseTwo.coneEvalLie_act
#print axioms PhaseTwo.coneEvalLie_act
#check @PhaseTwo.groupEvalLie_act
#print axioms PhaseTwo.groupEvalLie_act
#check @PhaseTwo.theoremC_splitting
#print axioms PhaseTwo.theoremC_splitting
#check @Rev59.Release.EvaluationBase
#print axioms Rev59.Release.EvaluationBase
#check @Rev59.Release.theoremA_core_arbitrary_field
#print axioms Rev59.Release.theoremA_core_arbitrary_field
#check @Rev59.Release.theoremA_natural
#print axioms Rev59.Release.theoremA_natural
#check @Rev59.Release.theoremA_strong_F_regular_algClosed
#print axioms Rev59.Release.theoremA_strong_F_regular_algClosed
#check @Rev59.Release.theoremA_central_isogeny
#print axioms Rev59.Release.theoremA_central_isogeny
#check @Rev59.Overlay.theoremA_levi_splitting_compat_field
#print axioms Rev59.Overlay.theoremA_levi_splitting_compat_field
#check @Rev59.Release.WeightsPackage
#print axioms Rev59.Release.WeightsPackage
#check @Rev59.Release.CanonicalPackage
#print axioms Rev59.Release.CanonicalPackage
#check @Rev59.Release.theoremB_core_algClosed
#print axioms Rev59.Release.theoremB_core_algClosed
#check @LeviCheck.leviGoodRestriction
#print axioms LeviCheck.leviGoodRestriction
#check @LeviCheck.theoremA_levi_factorization_field
#print axioms LeviCheck.theoremA_levi_factorization_field
#check @LeviCheck.theoremA_levi_surjective_field
#print axioms LeviCheck.theoremA_levi_surjective_field
#check @LeviCheck.theoremA_levi_images_field
#print axioms LeviCheck.theoremA_levi_images_field
#check @LeviCheck.theoremB_levi_good_kernel
#print axioms LeviCheck.theoremB_levi_good_kernel
#check @LeviCheck.theoremB_levi_rational
#print axioms LeviCheck.theoremB_levi_rational
#check @CharTwo.Extension.ConstantRees.IsSplitting
#print axioms CharTwo.Extension.ConstantRees.IsSplitting
#check @CharTwo.Extension.ConstantRees.IsSplitting.descend
#print axioms CharTwo.Extension.ConstantRees.IsSplitting.descend
#check @CharTwo.Extension.Splitting.canonicalSplittingAlgClosed_spec
#print axioms CharTwo.Extension.Splitting.canonicalSplittingAlgClosed_spec
