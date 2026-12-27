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
import PhaseTwo.GroundJets
import PhaseTwo.GroundGrade
import PhaseTwo.GroundRigid
import PhaseTwo.GroundStep
import PhaseTwo.GroundScalar
import PhaseTwo.GroundDefect
import PhaseTwo.GroundDescent
import PhaseTwo.GroundHomotopy
import PhaseTwo.ACArcs
import PhaseTwo.ACPull
import PhaseTwo.ACChart
import PhaseTwo.ACContraction
import PhaseTwo.ACRankOne
import PhaseTwo.ACRootPower
import PhaseTwo.ACPowerPath
import PhaseTwo.ACDegree
import PhaseTwo.ACWidth
import PhaseTwo.ACArcPower
import PhaseTwo.ACMinor
import PhaseTwo.ACDetection
import PhaseTwo.ACSimple
import PhaseTwo.ACSaturation
import PhaseTwo.ACWeights
import PhaseTwo.ACCrown
import PhaseTwo.ACMarkers
import PhaseTwo.ACPropagation
import PhaseTwo.ACIso
import PhaseTwo.ACHighest
import PhaseTwo.ACParity
import PhaseTwo.ACPivot
import PhaseTwo.ACConverse
import PhaseTwo.ACDiagram
import PhaseTwo.ACChain
import PhaseTwo.ACQuotient
import PhaseTwo.ACEtale
import PhaseTwo.ACTorus
import PhaseTwo.ACKernel
import PhaseTwo.ACCriterion
import PhaseTwo.Ground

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
#check @PhaseTwo.Ground.cone_ext
#print axioms PhaseTwo.Ground.cone_ext
#check @PhaseTwo.Ground.coeff_projection
#print axioms PhaseTwo.Ground.coeff_projection
#check @PhaseTwo.Ground.Realizes
#print axioms PhaseTwo.Ground.Realizes
#check @PhaseTwo.Ground.jet_terms
#print axioms PhaseTwo.Ground.jet_terms
#check @PhaseTwo.Ground.degree_mul
#print axioms PhaseTwo.Ground.degree_mul
#check @PhaseTwo.Ground.degree_act
#print axioms PhaseTwo.Ground.degree_act
#check @PhaseTwo.Ground.projection_act
#print axioms PhaseTwo.Ground.projection_act
#check @PhaseTwo.Ground.leading_product
#print axioms PhaseTwo.Ground.leading_product
#check @PhaseTwo.Ground.fixed_high_zero
#print axioms PhaseTwo.Ground.fixed_high_zero
#check @PhaseTwo.Ground.Displacement
#print axioms PhaseTwo.Ground.Displacement
#check @PhaseTwo.Ground.displacement_at
#print axioms PhaseTwo.Ground.displacement_at
#check @PhaseTwo.Ground.displacement_zero
#print axioms PhaseTwo.Ground.displacement_zero
#check @PhaseTwo.Ground.ProjectedRule
#print axioms PhaseTwo.Ground.ProjectedRule
#check @PhaseTwo.Ground.Below
#print axioms PhaseTwo.Ground.Below
#check @PhaseTwo.Ground.displacement_of_rule
#print axioms PhaseTwo.Ground.displacement_of_rule
#check @PhaseTwo.Ground.zero_error
#print axioms PhaseTwo.Ground.zero_error
#check @PhaseTwo.Ground.projected_square
#print axioms PhaseTwo.Ground.projected_square
#check @PhaseTwo.Ground.scalar_monomial
#print axioms PhaseTwo.Ground.scalar_monomial
#check @PhaseTwo.Ground.cone_action
#print axioms PhaseTwo.Ground.cone_action
#check @PhaseTwo.Ground.group_action
#print axioms PhaseTwo.Ground.group_action
#check @PhaseTwo.Ground.rational_projection
#print axioms PhaseTwo.Ground.rational_projection
#check @PhaseTwo.Ground.part_projection
#print axioms PhaseTwo.Ground.part_projection
#check @PhaseTwo.Ground.error
#print axioms PhaseTwo.Ground.error
#check @PhaseTwo.Ground.error_apply
#print axioms PhaseTwo.Ground.error_apply
#check @PhaseTwo.Ground.error_rational
#print axioms PhaseTwo.Ground.error_rational
#check @PhaseTwo.Ground.error_product
#print axioms PhaseTwo.Ground.error_product
#check @PhaseTwo.Ground.error_descend
#print axioms PhaseTwo.Ground.error_descend
#check @PhaseTwo.Ground.error_act
#print axioms PhaseTwo.Ground.error_act
#check @PhaseTwo.Ground.descend_equivariant
#print axioms PhaseTwo.Ground.descend_equivariant
#check @PhaseTwo.Ground.initial_rational
#print axioms PhaseTwo.Ground.initial_rational
#check @PhaseTwo.Ground.integration_error_zero
#print axioms PhaseTwo.Ground.integration_error_zero
#check @PhaseTwo.Ground.integration_descent
#print axioms PhaseTwo.Ground.integration_descent
#check @PhaseTwo.Ground.extended_ext
#print axioms PhaseTwo.Ground.extended_ext
#check @PhaseTwo.Ground.homotopy_scalar
#print axioms PhaseTwo.Ground.homotopy_scalar
#check @CharTwo.PhaseTwo.AC.path
#print axioms CharTwo.PhaseTwo.AC.path
#check @CharTwo.PhaseTwo.AC.path_eval
#print axioms CharTwo.PhaseTwo.AC.path_eval
#check @CharTwo.PhaseTwo.AC.path_constant
#print axioms CharTwo.PhaseTwo.AC.path_constant
#check @CharTwo.PhaseTwo.AC.path_linear
#print axioms CharTwo.PhaseTwo.AC.path_linear
#check @CharTwo.PhaseTwo.AC.path_bound
#print axioms CharTwo.PhaseTwo.AC.path_bound
#check @CharTwo.PhaseTwo.AC.coneFunctions
#print axioms CharTwo.PhaseTwo.AC.coneFunctions
#check @CharTwo.PhaseTwo.AC.mem_coneFunctions
#print axioms CharTwo.PhaseTwo.AC.mem_coneFunctions
#check @CharTwo.PhaseTwo.AC.regularAt
#print axioms CharTwo.PhaseTwo.AC.regularAt
#check @CharTwo.PhaseTwo.AC.regular_scalar
#print axioms CharTwo.PhaseTwo.AC.regular_scalar
#check @CharTwo.PhaseTwo.AC.regular_product
#print axioms CharTwo.PhaseTwo.AC.regular_product
#check @CharTwo.PhaseTwo.AC.coefficient_obstruction
#print axioms CharTwo.PhaseTwo.AC.coefficient_obstruction
#check @CharTwo.PhaseTwo.AC.RegularCoefficients
#print axioms CharTwo.PhaseTwo.AC.RegularCoefficients
#check @CharTwo.PhaseTwo.AC.regularCoefficients_of_cotangent
#print axioms CharTwo.PhaseTwo.AC.regularCoefficients_of_cotangent
#check @CharTwo.PhaseTwo.AC.regular_of_coefficients
#print axioms CharTwo.PhaseTwo.AC.regular_of_coefficients
#check @CharTwo.PhaseTwo.AC.cone_ext
#print axioms CharTwo.PhaseTwo.AC.cone_ext
#check @CharTwo.PhaseTwo.AC.involution_ext
#print axioms CharTwo.PhaseTwo.AC.involution_ext
#check @CharTwo.PhaseTwo.AC.Pullback
#print axioms CharTwo.PhaseTwo.AC.Pullback
#check @CharTwo.PhaseTwo.AC.exists_pullback
#print axioms CharTwo.PhaseTwo.AC.exists_pullback
#check @CharTwo.PhaseTwo.AC.Pullback.injective
#print axioms CharTwo.PhaseTwo.AC.Pullback.injective
#check @CharTwo.PhaseTwo.AC.Pullback.square
#print axioms CharTwo.PhaseTwo.AC.Pullback.square
#check @CharTwo.PhaseTwo.AC.Pullback.equivariant
#print axioms CharTwo.PhaseTwo.AC.Pullback.equivariant
#check @CharTwo.PhaseTwo.AC.Pullback.iso
#print axioms CharTwo.PhaseTwo.AC.Pullback.iso
#check @CharTwo.PhaseTwo.AC.jet
#print axioms CharTwo.PhaseTwo.AC.jet
#check @CharTwo.PhaseTwo.AC.jet_eval
#print axioms CharTwo.PhaseTwo.AC.jet_eval
#check @CharTwo.PhaseTwo.AC.jet_product
#print axioms CharTwo.PhaseTwo.AC.jet_product
#check @CharTwo.PhaseTwo.AC.all_of_jet
#print axioms CharTwo.PhaseTwo.AC.all_of_jet
#check @CharTwo.PhaseTwo.AC.denominators
#print axioms CharTwo.PhaseTwo.AC.denominators
#check @CharTwo.PhaseTwo.AC.localRange
#print axioms CharTwo.PhaseTwo.AC.localRange
#check @CharTwo.PhaseTwo.AC.mem_range_of_local
#print axioms CharTwo.PhaseTwo.AC.mem_range_of_local
#check @CharTwo.PhaseTwo.AC.PowerTest
#print axioms CharTwo.PhaseTwo.AC.PowerTest
#check @CharTwo.PhaseTwo.AC.PowerTest.regular
#print axioms CharTwo.PhaseTwo.AC.PowerTest.regular
#check @CharTwo.PhaseTwo.AC.PowerTest.local
#print axioms CharTwo.PhaseTwo.AC.PowerTest.local
#check @CharTwo.PhaseTwo.AC.PowerSpanning
#print axioms CharTwo.PhaseTwo.AC.PowerSpanning
#check @CharTwo.PhaseTwo.AC.PowerSpanning.iso
#print axioms CharTwo.PhaseTwo.AC.PowerSpanning.iso
#check @CharTwo.PhaseTwo.AC.contract_normalizes
#print axioms CharTwo.PhaseTwo.AC.contract_normalizes
#check @CharTwo.PhaseTwo.AC.commute_parameter
#print axioms CharTwo.PhaseTwo.AC.commute_parameter
#check @CharTwo.PhaseTwo.AC.simple_face
#print axioms CharTwo.PhaseTwo.AC.simple_face
#check @CharTwo.PhaseTwo.AC.lower_retract
#print axioms CharTwo.PhaseTwo.AC.lower_retract
#check @CharTwo.PhaseTwo.AC.contract_value
#print axioms CharTwo.PhaseTwo.AC.contract_value
#check @CharTwo.PhaseTwo.AC.minor_upper
#print axioms CharTwo.PhaseTwo.AC.minor_upper
#check @CharTwo.PhaseTwo.AC.minor_lower
#print axioms CharTwo.PhaseTwo.AC.minor_lower
#check @CharTwo.PhaseTwo.AC.minor_torus
#print axioms CharTwo.PhaseTwo.AC.minor_torus
#check @CharTwo.PhaseTwo.AC.minor_torus_left
#print axioms CharTwo.PhaseTwo.AC.minor_torus_left
#check @CharTwo.PhaseTwo.AC.minor_conj
#print axioms CharTwo.PhaseTwo.AC.minor_conj
#check @CharTwo.PhaseTwo.AC.minor_reflected
#print axioms CharTwo.PhaseTwo.AC.minor_reflected
#check @CharTwo.PhaseTwo.AC.minor_rank_one
#print axioms CharTwo.PhaseTwo.AC.minor_rank_one
#check @CharTwo.PhaseTwo.AC.minor_simple_cell
#print axioms CharTwo.PhaseTwo.AC.minor_simple_cell
#check @CharTwo.PhaseTwo.AC.first_mul
#print axioms CharTwo.PhaseTwo.AC.first_mul
#check @CharTwo.PhaseTwo.AC.first_odd
#print axioms CharTwo.PhaseTwo.AC.first_odd
#check @CharTwo.PhaseTwo.AC.first_scaled
#print axioms CharTwo.PhaseTwo.AC.first_scaled
#check @CharTwo.PhaseTwo.AC.RootPower
#print axioms CharTwo.PhaseTwo.AC.RootPower
#check @CharTwo.PhaseTwo.AC.rootPower_constant
#print axioms CharTwo.PhaseTwo.AC.rootPower_constant
#check @CharTwo.PhaseTwo.AC.minor_lower_power
#print axioms CharTwo.PhaseTwo.AC.minor_lower_power
#check @CharTwo.PhaseTwo.AC.minor_upper_power
#print axioms CharTwo.PhaseTwo.AC.minor_upper_power
#check @CharTwo.PhaseTwo.AC.polynomial_power
#print axioms CharTwo.PhaseTwo.AC.polynomial_power
#check @CharTwo.PhaseTwo.AC.shift_nonzero
#print axioms CharTwo.PhaseTwo.AC.shift_nonzero
#check @CharTwo.PhaseTwo.AC.shift
#print axioms CharTwo.PhaseTwo.AC.shift
#check @CharTwo.PhaseTwo.AC.shift_eval
#print axioms CharTwo.PhaseTwo.AC.shift_eval
#check @CharTwo.PhaseTwo.AC.PowerPath
#print axioms CharTwo.PhaseTwo.AC.PowerPath
#check @CharTwo.PhaseTwo.AC.PowerPath.step
#print axioms CharTwo.PhaseTwo.AC.PowerPath.step
#check @CharTwo.PhaseTwo.AC.PowerPath.torus
#print axioms CharTwo.PhaseTwo.AC.PowerPath.torus
#check @CharTwo.PhaseTwo.AC.preserving
#print axioms CharTwo.PhaseTwo.AC.preserving
#check @CharTwo.PhaseTwo.AC.preserving_root
#print axioms CharTwo.PhaseTwo.AC.preserving_root
#check @CharTwo.PhaseTwo.AC.preserving_torus
#print axioms CharTwo.PhaseTwo.AC.preserving_torus
#check @CharTwo.PhaseTwo.AC.Multiplicity
#print axioms CharTwo.PhaseTwo.AC.Multiplicity
#check @CharTwo.PhaseTwo.AC.minor_power_path
#print axioms CharTwo.PhaseTwo.AC.minor_power_path
#check @CharTwo.PhaseTwo.AC.incident_cascade
#print axioms CharTwo.PhaseTwo.AC.incident_cascade
#check @CharTwo.PhaseTwo.AC.degree_positive_root
#print axioms CharTwo.PhaseTwo.AC.degree_positive_root
#check @CharTwo.PhaseTwo.AC.positive_orbit
#print axioms CharTwo.PhaseTwo.AC.positive_orbit
#check @CharTwo.PhaseTwo.AC.EtaWeight
#print axioms CharTwo.PhaseTwo.AC.EtaWeight
#check @CharTwo.PhaseTwo.AC.EtaWeight.inv
#print axioms CharTwo.PhaseTwo.AC.EtaWeight.inv
#check @CharTwo.PhaseTwo.AC.EtaWeight.reverse
#print axioms CharTwo.PhaseTwo.AC.EtaWeight.reverse
#check @CharTwo.PhaseTwo.AC.eta_upper_bound
#print axioms CharTwo.PhaseTwo.AC.eta_upper_bound
#check @CharTwo.PhaseTwo.AC.eta_bounds
#print axioms CharTwo.PhaseTwo.AC.eta_bounds
#check @CharTwo.PhaseTwo.AC.reciprocal_orbit
#print axioms CharTwo.PhaseTwo.AC.reciprocal_orbit
#check @CharTwo.PhaseTwo.AC.weight_width
#print axioms CharTwo.PhaseTwo.AC.weight_width
#check @CharTwo.PhaseTwo.AC.induced_width
#print axioms CharTwo.PhaseTwo.AC.induced_width
#check @CharTwo.PhaseTwo.AC.minor_width
#print axioms CharTwo.PhaseTwo.AC.minor_width
#check @CharTwo.PhaseTwo.AC.odd_line
#print axioms CharTwo.PhaseTwo.AC.odd_line
#check @CharTwo.PhaseTwo.AC.dense_cancel
#print axioms CharTwo.PhaseTwo.AC.dense_cancel
#check @CharTwo.PhaseTwo.AC.shift_const
#print axioms CharTwo.PhaseTwo.AC.shift_const
#check @CharTwo.PhaseTwo.AC.shift_jet
#print axioms CharTwo.PhaseTwo.AC.shift_jet
#check @CharTwo.PhaseTwo.AC.shift_point
#print axioms CharTwo.PhaseTwo.AC.shift_point
#check @CharTwo.PhaseTwo.AC.arc_power_of_width
#print axioms CharTwo.PhaseTwo.AC.arc_power_of_width
#check @CharTwo.PhaseTwo.AC.Natural
#print axioms CharTwo.PhaseTwo.AC.Natural
#check @CharTwo.PhaseTwo.AC.minor_arc_power
#print axioms CharTwo.PhaseTwo.AC.minor_arc_power
#check @CharTwo.PhaseTwo.AC.lower_reference
#print axioms CharTwo.PhaseTwo.AC.lower_reference
#check @CharTwo.PhaseTwo.AC.extend_power
#print axioms CharTwo.PhaseTwo.AC.extend_power
#check @CharTwo.PhaseTwo.AC.minor_line_power
#print axioms CharTwo.PhaseTwo.AC.minor_line_power
#check @CharTwo.PhaseTwo.AC.minor_power_test
#print axioms CharTwo.PhaseTwo.AC.minor_power_test
#check @CharTwo.PhaseTwo.AC.kill_minor
#print axioms CharTwo.PhaseTwo.AC.kill_minor
#check @CharTwo.PhaseTwo.AC.annihilator
#print axioms CharTwo.PhaseTwo.AC.annihilator
#check @CharTwo.PhaseTwo.AC.annihilator_invariant
#print axioms CharTwo.PhaseTwo.AC.annihilator_invariant
#check @CharTwo.PhaseTwo.AC.annihilator_weight
#print axioms CharTwo.PhaseTwo.AC.annihilator_weight
#check @CharTwo.PhaseTwo.AC.annihilator_toral
#print axioms CharTwo.PhaseTwo.AC.annihilator_toral
#check @CharTwo.PhaseTwo.AC.OddCoroots
#print axioms CharTwo.PhaseTwo.AC.OddCoroots
#check @CharTwo.PhaseTwo.AC.ToralTest
#print axioms CharTwo.PhaseTwo.AC.ToralTest
#check @CharTwo.PhaseTwo.AC.annihilator_torus_zero
#print axioms CharTwo.PhaseTwo.AC.annihilator_torus_zero
#check @CharTwo.PhaseTwo.AC.annihilator_pair
#print axioms CharTwo.PhaseTwo.AC.annihilator_pair
#check @CharTwo.PhaseTwo.AC.annihilator_root
#print axioms CharTwo.PhaseTwo.AC.annihilator_root
#check @CharTwo.PhaseTwo.AC.annihilator_zero
#print axioms CharTwo.PhaseTwo.AC.annihilator_zero
#check @CharTwo.PhaseTwo.AC.iso_of_toral_test
#print axioms CharTwo.PhaseTwo.AC.iso_of_toral_test
#check @CharTwo.PhaseTwo.AC.Node
#print axioms CharTwo.PhaseTwo.AC.Node
#check @CharTwo.PhaseTwo.AC.cartan
#print axioms CharTwo.PhaseTwo.AC.cartan
#check @CharTwo.PhaseTwo.AC.rootSum
#print axioms CharTwo.PhaseTwo.AC.rootSum
#check @CharTwo.PhaseTwo.AC.coSum
#print axioms CharTwo.PhaseTwo.AC.coSum
#check @CharTwo.PhaseTwo.AC.node_root
#print axioms CharTwo.PhaseTwo.AC.node_root
#check @CharTwo.PhaseTwo.AC.cartan_diag
#print axioms CharTwo.PhaseTwo.AC.cartan_diag
#check @CharTwo.PhaseTwo.AC.cartan_other
#print axioms CharTwo.PhaseTwo.AC.cartan_other
#check @CharTwo.PhaseTwo.AC.cartan_zero
#print axioms CharTwo.PhaseTwo.AC.cartan_zero
#check @CharTwo.PhaseTwo.AC.pair_ext
#print axioms CharTwo.PhaseTwo.AC.pair_ext
#check @CharTwo.PhaseTwo.AC.pair_coSum
#print axioms CharTwo.PhaseTwo.AC.pair_coSum
#check @CharTwo.PhaseTwo.AC.coSum_add
#print axioms CharTwo.PhaseTwo.AC.coSum_add
#check @CharTwo.PhaseTwo.AC.coSum_sub
#print axioms CharTwo.PhaseTwo.AC.coSum_sub
#check @CharTwo.PhaseTwo.AC.coSum_smul
#print axioms CharTwo.PhaseTwo.AC.coSum_smul
#check @CharTwo.PhaseTwo.AC.coSum_single
#print axioms CharTwo.PhaseTwo.AC.coSum_single
#check @CharTwo.PhaseTwo.AC.rootSum_single
#print axioms CharTwo.PhaseTwo.AC.rootSum_single
#check @CharTwo.PhaseTwo.AC.rootSum_eq_zero
#print axioms CharTwo.PhaseTwo.AC.rootSum_eq_zero
#check @CharTwo.PhaseTwo.AC.cartan_nondegenerate
#print axioms CharTwo.PhaseTwo.AC.cartan_nondegenerate
#check @CharTwo.PhaseTwo.AC.coSum_injective
#print axioms CharTwo.PhaseTwo.AC.coSum_injective
#check @CharTwo.PhaseTwo.AC.coroot_reflection
#print axioms CharTwo.PhaseTwo.AC.coroot_reflection
#check @CharTwo.PhaseTwo.AC.root_coords
#print axioms CharTwo.PhaseTwo.AC.root_coords
#check @CharTwo.PhaseTwo.AC.SimpleIndependent
#print axioms CharTwo.PhaseTwo.AC.SimpleIndependent
#check @CharTwo.PhaseTwo.AC.SimpleSaturated
#print axioms CharTwo.PhaseTwo.AC.SimpleSaturated
#check @CharTwo.PhaseTwo.AC.opp
#print axioms CharTwo.PhaseTwo.AC.opp
#check @CharTwo.PhaseTwo.AC.opp_involutive
#print axioms CharTwo.PhaseTwo.AC.opp_involutive
#check @CharTwo.PhaseTwo.AC.dual_node
#print axioms CharTwo.PhaseTwo.AC.dual_node
#check @CharTwo.PhaseTwo.AC.dual_coSum
#print axioms CharTwo.PhaseTwo.AC.dual_coSum
#check @CharTwo.PhaseTwo.AC.cascade_coSum
#print axioms CharTwo.PhaseTwo.AC.cascade_coSum
#check @CharTwo.PhaseTwo.AC.sub_dual_cascade
#print axioms CharTwo.PhaseTwo.AC.sub_dual_cascade
#check @CharTwo.PhaseTwo.AC.saturated
#print axioms CharTwo.PhaseTwo.AC.saturated
#check @CharTwo.PhaseTwo.AC.coSum_reduce
#print axioms CharTwo.PhaseTwo.AC.coSum_reduce
#check @CharTwo.PhaseTwo.AC.independent_of_saturated
#print axioms CharTwo.PhaseTwo.AC.independent_of_saturated
#check @CharTwo.PhaseTwo.AC.OddWeights
#print axioms CharTwo.PhaseTwo.AC.OddWeights
#check @CharTwo.PhaseTwo.AC.lifted_rows
#print axioms CharTwo.PhaseTwo.AC.lifted_rows
#check @CharTwo.PhaseTwo.AC.oddWeights_of_independent
#print axioms CharTwo.PhaseTwo.AC.oddWeights_of_independent
#check @CharTwo.PhaseTwo.AC.OddWeights.saturated
#print axioms CharTwo.PhaseTwo.AC.OddWeights.saturated
#check @CharTwo.PhaseTwo.AC.oddWeights_iff_independent
#print axioms CharTwo.PhaseTwo.AC.oddWeights_iff_independent
#check @CharTwo.PhaseTwo.AC.oddWeights_iff_saturated
#print axioms CharTwo.PhaseTwo.AC.oddWeights_iff_saturated
#check @CharTwo.PhaseTwo.AC.OddWeights.pair_sum
#print axioms CharTwo.PhaseTwo.AC.OddWeights.pair_sum
#check @CharTwo.PhaseTwo.AC.OddWeights.pair_coSum
#print axioms CharTwo.PhaseTwo.AC.OddWeights.pair_coSum
#check @CharTwo.PhaseTwo.AC.OddWeights.oddCoroots
#print axioms CharTwo.PhaseTwo.AC.OddWeights.oddCoroots
#check @CharTwo.PhaseTwo.AC.Crown
#print axioms CharTwo.PhaseTwo.AC.Crown
#check @CharTwo.PhaseTwo.AC.Crown.out
#print axioms CharTwo.PhaseTwo.AC.Crown.out
#check @CharTwo.PhaseTwo.AC.Crown.back
#print axioms CharTwo.PhaseTwo.AC.Crown.back
#check @CharTwo.PhaseTwo.AC.off
#print axioms CharTwo.PhaseTwo.AC.off
#check @CharTwo.PhaseTwo.AC.rootSum_injective
#print axioms CharTwo.PhaseTwo.AC.rootSum_injective
#check @CharTwo.PhaseTwo.AC.closure_coords
#print axioms CharTwo.PhaseTwo.AC.closure_coords
#check @CharTwo.PhaseTwo.AC.crown_cover
#print axioms CharTwo.PhaseTwo.AC.crown_cover
#check @CharTwo.PhaseTwo.AC.Crown.mem
#print axioms CharTwo.PhaseTwo.AC.Crown.mem
#check @CharTwo.PhaseTwo.AC.Crown.out_nonneg
#print axioms CharTwo.PhaseTwo.AC.Crown.out_nonneg
#check @CharTwo.PhaseTwo.AC.Crown.back_pos
#print axioms CharTwo.PhaseTwo.AC.Crown.back_pos
#check @CharTwo.PhaseTwo.AC.Crown.back_nonneg
#print axioms CharTwo.PhaseTwo.AC.Crown.back_nonneg
#check @CharTwo.PhaseTwo.AC.Crown.back_sum
#print axioms CharTwo.PhaseTwo.AC.Crown.back_sum
#check @CharTwo.PhaseTwo.AC.off_diag
#print axioms CharTwo.PhaseTwo.AC.off_diag
#check @CharTwo.PhaseTwo.AC.off_nonneg
#print axioms CharTwo.PhaseTwo.AC.off_nonneg
#check @CharTwo.PhaseTwo.AC.off_zero
#print axioms CharTwo.PhaseTwo.AC.off_zero
#check @CharTwo.PhaseTwo.AC.off_pos
#print axioms CharTwo.PhaseTwo.AC.off_pos
#check @CharTwo.PhaseTwo.AC.off_entry
#print axioms CharTwo.PhaseTwo.AC.off_entry
#check @CharTwo.PhaseTwo.AC.row_pair
#print axioms CharTwo.PhaseTwo.AC.row_pair
#check @CharTwo.PhaseTwo.AC.Crown.row
#print axioms CharTwo.PhaseTwo.AC.Crown.row
#check @CharTwo.PhaseTwo.AC.Crown.entry_le
#print axioms CharTwo.PhaseTwo.AC.Crown.entry_le
#check @CharTwo.PhaseTwo.AC.Crown.closed
#print axioms CharTwo.PhaseTwo.AC.Crown.closed
#check @CharTwo.PhaseTwo.AC.Crown.marked
#print axioms CharTwo.PhaseTwo.AC.Crown.marked
#check @CharTwo.PhaseTwo.AC.anti_even
#print axioms CharTwo.PhaseTwo.AC.anti_even
#check @CharTwo.PhaseTwo.AC.Crown.opp_back
#print axioms CharTwo.PhaseTwo.AC.Crown.opp_back
#check @CharTwo.PhaseTwo.AC.Crown.mark_one
#print axioms CharTwo.PhaseTwo.AC.Crown.mark_one
#check @CharTwo.PhaseTwo.AC.Crown.no_other
#print axioms CharTwo.PhaseTwo.AC.Crown.no_other
#check @CharTwo.PhaseTwo.AC.Crown.natural
#print axioms CharTwo.PhaseTwo.AC.Crown.natural
#check @CharTwo.PhaseTwo.AC.Crown.induction
#print axioms CharTwo.PhaseTwo.AC.Crown.induction
#check @CharTwo.PhaseTwo.AC.Crown.all_one
#print axioms CharTwo.PhaseTwo.AC.Crown.all_one
#check @CharTwo.PhaseTwo.AC.RowBound
#print axioms CharTwo.PhaseTwo.AC.RowBound
#check @CharTwo.PhaseTwo.AC.rowBound
#print axioms CharTwo.PhaseTwo.AC.rowBound
#check @CharTwo.PhaseTwo.AC.Kills
#print axioms CharTwo.PhaseTwo.AC.Kills
#check @CharTwo.PhaseTwo.AC.Vanishing
#print axioms CharTwo.PhaseTwo.AC.Vanishing
#check @CharTwo.PhaseTwo.AC.Kills.value
#print axioms CharTwo.PhaseTwo.AC.Kills.value
#check @CharTwo.PhaseTwo.AC.Kills.reflect
#print axioms CharTwo.PhaseTwo.AC.Kills.reflect
#check @CharTwo.PhaseTwo.AC.odd_one
#print axioms CharTwo.PhaseTwo.AC.odd_one
#check @CharTwo.PhaseTwo.AC.Vanishing.central
#print axioms CharTwo.PhaseTwo.AC.Vanishing.central
#check @CharTwo.PhaseTwo.AC.Vanishing.expansion
#print axioms CharTwo.PhaseTwo.AC.Vanishing.expansion
#check @CharTwo.PhaseTwo.AC.Vanishing.advance
#print axioms CharTwo.PhaseTwo.AC.Vanishing.advance
#check @CharTwo.PhaseTwo.AC.toralTest
#print axioms CharTwo.PhaseTwo.AC.toralTest
#check @CharTwo.PhaseTwo.AC.iso_of_independent
#print axioms CharTwo.PhaseTwo.AC.iso_of_independent
#check @CharTwo.PhaseTwo.AC.Supported
#print axioms CharTwo.PhaseTwo.AC.Supported
#check @CharTwo.PhaseTwo.AC.HighestCoords
#print axioms CharTwo.PhaseTwo.AC.HighestCoords
#check @CharTwo.PhaseTwo.AC.supported_full
#print axioms CharTwo.PhaseTwo.AC.supported_full
#check @CharTwo.PhaseTwo.AC.Supported.perp
#print axioms CharTwo.PhaseTwo.AC.Supported.perp
#check @CharTwo.PhaseTwo.AC.height_max_dominant
#print axioms CharTwo.PhaseTwo.AC.height_max_dominant
#check @CharTwo.PhaseTwo.AC.highest_longest
#print axioms CharTwo.PhaseTwo.AC.highest_longest
#check @CharTwo.PhaseTwo.AC.HighestCoords.nodes
#print axioms CharTwo.PhaseTwo.AC.HighestCoords.nodes
#check @CharTwo.PhaseTwo.AC.HighestCoords.mem
#print axioms CharTwo.PhaseTwo.AC.HighestCoords.mem
#check @CharTwo.PhaseTwo.AC.HighestCoords.comem
#print axioms CharTwo.PhaseTwo.AC.HighestCoords.comem
#check @CharTwo.PhaseTwo.AC.HighestCoords.active
#print axioms CharTwo.PhaseTwo.AC.HighestCoords.active
#check @CharTwo.PhaseTwo.AC.HighestCoords.connected
#print axioms CharTwo.PhaseTwo.AC.HighestCoords.connected
#check @CharTwo.PhaseTwo.AC.HighestCoords.longest
#print axioms CharTwo.PhaseTwo.AC.HighestCoords.longest
#check @CharTwo.PhaseTwo.AC.even_symmetric_sum
#print axioms CharTwo.PhaseTwo.AC.even_symmetric_sum
#check @CharTwo.PhaseTwo.AC.deficit
#print axioms CharTwo.PhaseTwo.AC.deficit
#check @CharTwo.PhaseTwo.AC.deficit_nonneg
#print axioms CharTwo.PhaseTwo.AC.deficit_nonneg
#check @CharTwo.PhaseTwo.AC.entry_bound
#print axioms CharTwo.PhaseTwo.AC.entry_bound
#check @CharTwo.PhaseTwo.AC.off_length
#print axioms CharTwo.PhaseTwo.AC.off_length
#check @CharTwo.PhaseTwo.AC.off_equal
#print axioms CharTwo.PhaseTwo.AC.off_equal
#check @CharTwo.PhaseTwo.AC.off_even
#print axioms CharTwo.PhaseTwo.AC.off_even
#check @CharTwo.PhaseTwo.AC.even_deficit
#print axioms CharTwo.PhaseTwo.AC.even_deficit
#check @CharTwo.PhaseTwo.AC.HighestCoords.length_coeff
#print axioms CharTwo.PhaseTwo.AC.HighestCoords.length_coeff
#check @CharTwo.PhaseTwo.AC.HighestCoords.one_longest
#print axioms CharTwo.PhaseTwo.AC.HighestCoords.one_longest
#check @CharTwo.PhaseTwo.AC.HighestCoords.back
#print axioms CharTwo.PhaseTwo.AC.HighestCoords.back
#check @CharTwo.PhaseTwo.AC.HighestCoords.back_nonneg
#print axioms CharTwo.PhaseTwo.AC.HighestCoords.back_nonneg
#check @CharTwo.PhaseTwo.AC.HighestCoords.self_sum
#print axioms CharTwo.PhaseTwo.AC.HighestCoords.self_sum
#check @CharTwo.PhaseTwo.AC.HighestCoords.back_eq
#print axioms CharTwo.PhaseTwo.AC.HighestCoords.back_eq
#check @CharTwo.PhaseTwo.AC.HighestCoords.sum_deficit
#print axioms CharTwo.PhaseTwo.AC.HighestCoords.sum_deficit
#check @CharTwo.PhaseTwo.AC.HighestCoords.sum_ne_one
#print axioms CharTwo.PhaseTwo.AC.HighestCoords.sum_ne_one
#check @CharTwo.PhaseTwo.AC.HighestCoords.pivot
#print axioms CharTwo.PhaseTwo.AC.HighestCoords.pivot
#check @CharTwo.PhaseTwo.AC.odd_pivot
#print axioms CharTwo.PhaseTwo.AC.odd_pivot
#check @CharTwo.PhaseTwo.AC.reducePair
#print axioms CharTwo.PhaseTwo.AC.reducePair
#check @CharTwo.PhaseTwo.AC.reducePair_apply
#print axioms CharTwo.PhaseTwo.AC.reducePair_apply
#check @CharTwo.PhaseTwo.AC.cascade_independent
#print axioms CharTwo.PhaseTwo.AC.cascade_independent
#check @CharTwo.PhaseTwo.AC.independent_iff_rowBound_saturated
#print axioms CharTwo.PhaseTwo.AC.independent_iff_rowBound_saturated
#check @CharTwo.PhaseTwo.AC.independent_iff_cartan
#print axioms CharTwo.PhaseTwo.AC.independent_iff_cartan
#check @CharTwo.PhaseTwo.AC.CartanChain
#print axioms CharTwo.PhaseTwo.AC.CartanChain
#check @CharTwo.PhaseTwo.AC.ClosedIn
#print axioms CharTwo.PhaseTwo.AC.ClosedIn
#check @CharTwo.PhaseTwo.AC.TypeAC
#print axioms CharTwo.PhaseTwo.AC.TypeAC
#check @CharTwo.PhaseTwo.AC.CartanChain.first
#print axioms CharTwo.PhaseTwo.AC.CartanChain.first
#check @CharTwo.PhaseTwo.AC.CartanChain.low
#print axioms CharTwo.PhaseTwo.AC.CartanChain.low
#check @CharTwo.PhaseTwo.AC.CartanChain.bound
#print axioms CharTwo.PhaseTwo.AC.CartanChain.bound
#check @CharTwo.PhaseTwo.AC.TypeAC.rowBound
#print axioms CharTwo.PhaseTwo.AC.TypeAC.rowBound
#check @CharTwo.PhaseTwo.AC.low_vertex
#print axioms CharTwo.PhaseTwo.AC.low_vertex
#check @CharTwo.PhaseTwo.AC.low_unique
#print axioms CharTwo.PhaseTwo.AC.low_unique
#check @CharTwo.PhaseTwo.AC.next_low
#print axioms CharTwo.PhaseTwo.AC.next_low
#check @CharTwo.PhaseTwo.AC.prepend_chain
#print axioms CharTwo.PhaseTwo.AC.prepend_chain
#check @CharTwo.PhaseTwo.AC.IsBlock
#print axioms CharTwo.PhaseTwo.AC.IsBlock
#check @CharTwo.PhaseTwo.AC.block_from
#print axioms CharTwo.PhaseTwo.AC.block_from
#check @CharTwo.PhaseTwo.AC.block_cover
#print axioms CharTwo.PhaseTwo.AC.block_cover
#check @CharTwo.PhaseTwo.AC.rowBound_iff_typeAC
#print axioms CharTwo.PhaseTwo.AC.rowBound_iff_typeAC
#check @CharTwo.PhaseTwo.AC.restriction
#print axioms CharTwo.PhaseTwo.AC.restriction
#check @CharTwo.PhaseTwo.AC.KernelChars
#print axioms CharTwo.PhaseTwo.AC.KernelChars
#check @CharTwo.PhaseTwo.AC.cartanMatrix
#print axioms CharTwo.PhaseTwo.AC.cartanMatrix
#check @CharTwo.PhaseTwo.AC.det_ne_zero
#print axioms CharTwo.PhaseTwo.AC.det_ne_zero
#check @CharTwo.PhaseTwo.AC.det_smul_mem
#print axioms CharTwo.PhaseTwo.AC.det_smul_mem
#check @CharTwo.PhaseTwo.AC.kernelChars_finite
#print axioms CharTwo.PhaseTwo.AC.kernelChars_finite
#check @CharTwo.PhaseTwo.AC.OddWeights.annihilate
#print axioms CharTwo.PhaseTwo.AC.OddWeights.annihilate
#check @CharTwo.PhaseTwo.AC.kernelChars_lift
#print axioms CharTwo.PhaseTwo.AC.kernelChars_lift
#check @CharTwo.PhaseTwo.AC.odd_card_of_annihilator
#print axioms CharTwo.PhaseTwo.AC.odd_card_of_annihilator
#check @CharTwo.PhaseTwo.AC.kernelChars_odd_iff
#print axioms CharTwo.PhaseTwo.AC.kernelChars_odd_iff
#check @CharTwo.PhaseTwo.AC.independent_iff_typeAC_odd
#print axioms CharTwo.PhaseTwo.AC.independent_iff_typeAC_odd
#check @CharTwo.PhaseTwo.AC.SplitFiniteEtale
#print axioms CharTwo.PhaseTwo.AC.SplitFiniteEtale
#check @CharTwo.PhaseTwo.AC.finiteEtale_of_reduced
#print axioms CharTwo.PhaseTwo.AC.finiteEtale_of_reduced
#check @CharTwo.PhaseTwo.AC.SplitFiniteEtale.reduced
#print axioms CharTwo.PhaseTwo.AC.SplitFiniteEtale.reduced
#check @CharTwo.PhaseTwo.AC.odd_double_injective
#print axioms CharTwo.PhaseTwo.AC.odd_double_injective
#check @CharTwo.PhaseTwo.AC.square_coeff
#print axioms CharTwo.PhaseTwo.AC.square_coeff
#check @CharTwo.PhaseTwo.AC.reduced_diagonalizable
#print axioms CharTwo.PhaseTwo.AC.reduced_diagonalizable
#check @CharTwo.PhaseTwo.AC.odd_of_reduced_diagonalizable
#print axioms CharTwo.PhaseTwo.AC.odd_of_reduced_diagonalizable
#check @CharTwo.PhaseTwo.AC.diagonalizable_etale_iff
#print axioms CharTwo.PhaseTwo.AC.diagonalizable_etale_iff
#check @CharTwo.PhaseTwo.AC.KernelAlgebra
#print axioms CharTwo.PhaseTwo.AC.KernelAlgebra
#check @CharTwo.PhaseTwo.AC.kernel_etale_iff
#print axioms CharTwo.PhaseTwo.AC.kernel_etale_iff
#check @CharTwo.PhaseTwo.AC.corootProduct
#print axioms CharTwo.PhaseTwo.AC.corootProduct
#check @CharTwo.PhaseTwo.AC.monomials
#print axioms CharTwo.PhaseTwo.AC.monomials
#check @CharTwo.PhaseTwo.AC.monomials_single
#print axioms CharTwo.PhaseTwo.AC.monomials_single
#check @CharTwo.PhaseTwo.AC.free_basis
#print axioms CharTwo.PhaseTwo.AC.free_basis
#check @CharTwo.PhaseTwo.AC.pairing_single
#print axioms CharTwo.PhaseTwo.AC.pairing_single
#check @CharTwo.PhaseTwo.AC.corootProduct_eval
#print axioms CharTwo.PhaseTwo.AC.corootProduct_eval
#check @CharTwo.PhaseTwo.AC.corootProduct_one
#print axioms CharTwo.PhaseTwo.AC.corootProduct_one
#check @CharTwo.PhaseTwo.AC.scTorusMap
#print axioms CharTwo.PhaseTwo.AC.scTorusMap
#check @CharTwo.PhaseTwo.AC.scTorusMap_natural
#print axioms CharTwo.PhaseTwo.AC.scTorusMap_natural
#check @CharTwo.PhaseTwo.AC.scTorusMap_one
#print axioms CharTwo.PhaseTwo.AC.scTorusMap_one
#check @CharTwo.PhaseTwo.AC.charPoints
#print axioms CharTwo.PhaseTwo.AC.charPoints
#check @CharTwo.PhaseTwo.AC.charPoints_apply
#print axioms CharTwo.PhaseTwo.AC.charPoints_apply
#check @CharTwo.PhaseTwo.AC.kernelCoordinates
#print axioms CharTwo.PhaseTwo.AC.kernelCoordinates
#check @CharTwo.PhaseTwo.AC.kernelCoordinates_eval
#print axioms CharTwo.PhaseTwo.AC.kernelCoordinates_eval
#check @CharTwo.PhaseTwo.AC.kernelCoordinates_mem
#print axioms CharTwo.PhaseTwo.AC.kernelCoordinates_mem
#check @CharTwo.PhaseTwo.AC.kernelFun
#print axioms CharTwo.PhaseTwo.AC.kernelFun
#check @CharTwo.PhaseTwo.AC.kernelFun_bijective
#print axioms CharTwo.PhaseTwo.AC.kernelFun_bijective
#check @CharTwo.PhaseTwo.AC.kernelFun_natural
#print axioms CharTwo.PhaseTwo.AC.kernelFun_natural
#check @CharTwo.PhaseTwo.AC.RepresentsKernel
#print axioms CharTwo.PhaseTwo.AC.RepresentsKernel
#check @CharTwo.PhaseTwo.AC.EtaleDerivedCover
#print axioms CharTwo.PhaseTwo.AC.EtaleDerivedCover
#check @CharTwo.PhaseTwo.AC.TypeACEtaleCover
#print axioms CharTwo.PhaseTwo.AC.TypeACEtaleCover
#check @CharTwo.PhaseTwo.AC.kernelRepresentation
#print axioms CharTwo.PhaseTwo.AC.kernelRepresentation
#check @CharTwo.PhaseTwo.AC.RepresentsKernel.transport
#print axioms CharTwo.PhaseTwo.AC.RepresentsKernel.transport
#check @CharTwo.PhaseTwo.AC.RepresentsKernel.unique
#print axioms CharTwo.PhaseTwo.AC.RepresentsKernel.unique
#check @CharTwo.PhaseTwo.AC.RepresentsKernel.etale_iff
#print axioms CharTwo.PhaseTwo.AC.RepresentsKernel.etale_iff
#check @CharTwo.PhaseTwo.AC.etale_iff_odd
#print axioms CharTwo.PhaseTwo.AC.etale_iff_odd
#check @CharTwo.PhaseTwo.AC.etale_iff_saturated
#print axioms CharTwo.PhaseTwo.AC.etale_iff_saturated
#check @CharTwo.PhaseTwo.AC.independent_iff_typeACEtaleCover
#print axioms CharTwo.PhaseTwo.AC.independent_iff_typeACEtaleCover
#check @CharTwo.PhaseTwo.AC.iso_of_typeACEtaleCover
#print axioms CharTwo.PhaseTwo.AC.iso_of_typeACEtaleCover
#check @CharTwo.PhaseTwo.AC.first_four
#print axioms CharTwo.PhaseTwo.AC.first_four
#check @PhaseTwo.Ground.Absolute
#print axioms PhaseTwo.Ground.Absolute
#check @PhaseTwo.Ground.GeometricIntegration
#print axioms PhaseTwo.Ground.GeometricIntegration
#check @PhaseTwo.Ground.unique_over_field
#print axioms PhaseTwo.Ground.unique_over_field
#check @PhaseTwo.Ground.iso_of_absolute
#print axioms PhaseTwo.Ground.iso_of_absolute
#check @PhaseTwo.Ground.geometric_contraction
#print axioms PhaseTwo.Ground.geometric_contraction
#check @PhaseTwo.Ground.geometric_contraction_of_stable
#print axioms PhaseTwo.Ground.geometric_contraction_of_stable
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
