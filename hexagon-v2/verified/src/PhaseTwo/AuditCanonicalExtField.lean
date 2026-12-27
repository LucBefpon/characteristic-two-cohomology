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
import PhaseTwo.CanonicalExtend
import PhaseTwo.CanonicalExtract
import PhaseTwo.CanonicalAdvanceSupport
import PhaseTwo.CanonicalAdvance
import PhaseTwo.CanonicalRestricted
import PhaseTwo.CanonicalFinite
import PhaseTwo.CanonicalHomotopy
import PhaseTwo.CanonicalProjection
import PhaseTwo.CanonicalDegrees
import PhaseTwo.CanonicalProjectionChange
import PhaseTwo.CanonicalExtDegrees
import PhaseTwo.CanonicalTruncate
import PhaseTwo.CanonicalCohomology
import PhaseTwo.CanonicalBaseChange
import PhaseTwo.CanonicalDual
import PhaseTwo.CanonicalRational
import PhaseTwo.ABReviewCentral
import PhaseTwo.ABReviewScalar
import PhaseTwo.ABReviewLevi
import PhaseTwo.ABReviewSymbol
import PhaseTwo.ABReviewUnique
import PhaseTwo.ABGeometricDetect
import PhaseTwo.CanonicalRationalGeometric
import PhaseTwo.CanonicalRationalCoaction
import PhaseTwo.CanonicalFieldAction
import PhaseTwo.CanonicalDualChange
import PhaseTwo.ABCanonicalLine
import PhaseTwo.CanonicalGenerator
import PhaseTwo.CanonicalFixed
import PhaseTwo.ABCanonicalAction
import PhaseTwo.ABCanonicalClassification
import PhaseTwo.ABCanonicalDerived
import PhaseTwo.CanonicalExtField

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
#check @PhaseTwo.CanonicalField.prolong
#print axioms PhaseTwo.CanonicalField.prolong
#check @PhaseTwo.CanonicalField.prolong_base
#print axioms PhaseTwo.CanonicalField.prolong_base
#check @PhaseTwo.CanonicalField.coind_ext
#print axioms PhaseTwo.CanonicalField.coind_ext
#check @PhaseTwo.CanonicalField.push
#print axioms PhaseTwo.CanonicalField.push
#check @PhaseTwo.CanonicalField.upStep
#print axioms PhaseTwo.CanonicalField.upStep
#check @PhaseTwo.CanonicalField.upStep_at
#print axioms PhaseTwo.CanonicalField.upStep_at
#check @PhaseTwo.CanonicalField.up
#print axioms PhaseTwo.CanonicalField.up
#check @PhaseTwo.CanonicalField.up_zero
#print axioms PhaseTwo.CanonicalField.up_zero
#check @PhaseTwo.CanonicalField.up_at
#print axioms PhaseTwo.CanonicalField.up_at
#check @PhaseTwo.CanonicalField.up_scale
#print axioms PhaseTwo.CanonicalField.up_scale
#check @PhaseTwo.CanonicalField.up_ext
#print axioms PhaseTwo.CanonicalField.up_ext
#check @PhaseTwo.CanonicalField.up_d
#print axioms PhaseTwo.CanonicalField.up_d
#check @PhaseTwo.CanonicalField.Down
#print axioms PhaseTwo.CanonicalField.Down
#check @PhaseTwo.CanonicalField.down_mul
#print axioms PhaseTwo.CanonicalField.down_mul
#check @PhaseTwo.CanonicalField.down_scale
#print axioms PhaseTwo.CanonicalField.down_scale
#check @PhaseTwo.CanonicalField.readArgs
#print axioms PhaseTwo.CanonicalField.readArgs
#check @PhaseTwo.CanonicalField.downStep
#print axioms PhaseTwo.CanonicalField.downStep
#check @PhaseTwo.CanonicalField.downBase
#print axioms PhaseTwo.CanonicalField.downBase
#check @PhaseTwo.CanonicalField.down
#print axioms PhaseTwo.CanonicalField.down
#check @PhaseTwo.CanonicalField.down_zero
#print axioms PhaseTwo.CanonicalField.down_zero
#check @PhaseTwo.CanonicalField.down_at
#print axioms PhaseTwo.CanonicalField.down_at
#check @PhaseTwo.CanonicalField.down_d
#print axioms PhaseTwo.CanonicalField.down_d
#check @PhaseTwo.CanonicalField.down_up
#print axioms PhaseTwo.CanonicalField.down_up
#check @PhaseTwo.CanonicalField.small
#print axioms PhaseTwo.CanonicalField.small
#check @PhaseTwo.CanonicalField.up_mem
#print axioms PhaseTwo.CanonicalField.up_mem
#check @PhaseTwo.CanonicalField.small_bounded
#print axioms PhaseTwo.CanonicalField.small_bounded
#check @PhaseTwo.CanonicalField.small_iff
#print axioms PhaseTwo.CanonicalField.small_iff
#check @PhaseTwo.CanonicalField.finite_support_injective
#print axioms PhaseTwo.CanonicalField.finite_support_injective
#check @PhaseTwo.CanonicalField.injective_factor
#print axioms PhaseTwo.CanonicalField.injective_factor
#check @PhaseTwo.CanonicalField.advance_of_le
#print axioms PhaseTwo.CanonicalField.advance_of_le
#check @PhaseTwo.CanonicalField.advance
#print axioms PhaseTwo.CanonicalField.advance
#check @PhaseTwo.CanonicalField.restricted_injective
#print axioms PhaseTwo.CanonicalField.restricted_injective
#check @PhaseTwo.CanonicalField.under
#print axioms PhaseTwo.CanonicalField.under
#check @PhaseTwo.CanonicalField.includeAt
#print axioms PhaseTwo.CanonicalField.includeAt
#check @PhaseTwo.CanonicalField.extractAt
#print axioms PhaseTwo.CanonicalField.extractAt
#check @PhaseTwo.CanonicalField.extract_include
#print axioms PhaseTwo.CanonicalField.extract_include
#check @PhaseTwo.CanonicalField.finitePart
#print axioms PhaseTwo.CanonicalField.finitePart
#check @PhaseTwo.CanonicalField.finite_iff
#print axioms PhaseTwo.CanonicalField.finite_iff
#check @PhaseTwo.CanonicalField.finite_zero
#print axioms PhaseTwo.CanonicalField.finite_zero
#check @PhaseTwo.CanonicalField.finite_d
#print axioms PhaseTwo.CanonicalField.finite_d
#check @PhaseTwo.CanonicalField.finite_injective
#print axioms PhaseTwo.CanonicalField.finite_injective
#check @PhaseTwo.CanonicalField.rd
#print axioms PhaseTwo.CanonicalField.rd
#check @PhaseTwo.CanonicalField.rd_exact
#print axioms PhaseTwo.CanonicalField.rd_exact
#check @PhaseTwo.CanonicalField.finite_homotopy
#print axioms PhaseTwo.CanonicalField.finite_homotopy
#check @PhaseTwo.CanonicalField.proj
#print axioms PhaseTwo.CanonicalField.proj
#check @PhaseTwo.CanonicalField.proj_zero
#print axioms PhaseTwo.CanonicalField.proj_zero
#check @PhaseTwo.CanonicalField.proj_at
#print axioms PhaseTwo.CanonicalField.proj_at
#check @PhaseTwo.CanonicalField.proj_mem
#print axioms PhaseTwo.CanonicalField.proj_mem
#check @PhaseTwo.CanonicalField.proj_fixed
#print axioms PhaseTwo.CanonicalField.proj_fixed
#check @PhaseTwo.CanonicalField.proj_smul
#print axioms PhaseTwo.CanonicalField.proj_smul
#check @PhaseTwo.CanonicalField.proj_d
#print axioms PhaseTwo.CanonicalField.proj_d
#check @PhaseTwo.CanonicalField.proj_killed
#print axioms PhaseTwo.CanonicalField.proj_killed
#check @PhaseTwo.CanonicalField.proj_torsion
#print axioms PhaseTwo.CanonicalField.proj_torsion
#check @PhaseTwo.CanonicalField.proj_supported
#print axioms PhaseTwo.CanonicalField.proj_supported
#check @PhaseTwo.CanonicalField.Compatible
#print axioms PhaseTwo.CanonicalField.Compatible
#check @PhaseTwo.CanonicalField.Compatible.span
#print axioms PhaseTwo.CanonicalField.Compatible.span
#check @PhaseTwo.CanonicalField.Compatible.irrelevant_eq
#print axioms PhaseTwo.CanonicalField.Compatible.irrelevant_eq
#check @PhaseTwo.CanonicalField.Compatible.killed_iff
#print axioms PhaseTwo.CanonicalField.Compatible.killed_iff
#check @PhaseTwo.CanonicalField.Compatible.up_torsion
#print axioms PhaseTwo.CanonicalField.Compatible.up_torsion
#check @PhaseTwo.CanonicalField.Compatible.down_torsion
#print axioms PhaseTwo.CanonicalField.Compatible.down_torsion
#check @PhaseTwo.CanonicalField.Compatible.up_degree
#print axioms PhaseTwo.CanonicalField.Compatible.up_degree
#check @PhaseTwo.CanonicalField.Compatible.down_degree
#print axioms PhaseTwo.CanonicalField.Compatible.down_degree
#check @PhaseTwo.CanonicalField.Compatible.of_base
#print axioms PhaseTwo.CanonicalField.Compatible.of_base
#check @PhaseTwo.CanonicalField.ext_noetherian
#print axioms PhaseTwo.CanonicalField.ext_noetherian
#check @PhaseTwo.CanonicalField.ext_piece
#print axioms PhaseTwo.CanonicalField.ext_piece
#check @PhaseTwo.CanonicalField.compatible_ext
#print axioms PhaseTwo.CanonicalField.compatible_ext
#check @PhaseTwo.CanonicalField.cut
#print axioms PhaseTwo.CanonicalField.cut
#check @PhaseTwo.CanonicalField.cut_sub
#print axioms PhaseTwo.CanonicalField.cut_sub
#check @PhaseTwo.CanonicalField.cut_d
#print axioms PhaseTwo.CanonicalField.cut_d
#check @PhaseTwo.CanonicalField.Compatible.cut_degree
#print axioms PhaseTwo.CanonicalField.Compatible.cut_degree
#check @PhaseTwo.CanonicalField.Compatible.cut_torsion
#print axioms PhaseTwo.CanonicalField.Compatible.cut_torsion
#check @PhaseTwo.CanonicalField.Compatible.truncate
#print axioms PhaseTwo.CanonicalField.Compatible.truncate
#check @PhaseTwo.CanonicalField.through
#print axioms PhaseTwo.CanonicalField.through
#check @PhaseTwo.CanonicalField.through_cls
#print axioms PhaseTwo.CanonicalField.through_cls
#check @PhaseTwo.CanonicalField.Compatible.up_incoming
#print axioms PhaseTwo.CanonicalField.Compatible.up_incoming
#check @PhaseTwo.CanonicalField.Compatible.down_incoming
#print axioms PhaseTwo.CanonicalField.Compatible.down_incoming
#check @PhaseTwo.CanonicalField.Compatible.cycleUp
#print axioms PhaseTwo.CanonicalField.Compatible.cycleUp
#check @PhaseTwo.CanonicalField.Compatible.cycleDown
#print axioms PhaseTwo.CanonicalField.Compatible.cycleDown
#check @PhaseTwo.CanonicalField.Compatible.localUp
#print axioms PhaseTwo.CanonicalField.Compatible.localUp
#check @PhaseTwo.CanonicalField.Compatible.localDown
#print axioms PhaseTwo.CanonicalField.Compatible.localDown
#check @PhaseTwo.CanonicalField.Compatible.up_cls
#print axioms PhaseTwo.CanonicalField.Compatible.up_cls
#check @PhaseTwo.CanonicalField.Compatible.down_cls
#print axioms PhaseTwo.CanonicalField.Compatible.down_cls
#check @PhaseTwo.CanonicalField.Compatible.up_smul
#print axioms PhaseTwo.CanonicalField.Compatible.up_smul
#check @PhaseTwo.CanonicalField.Compatible.down_up
#print axioms PhaseTwo.CanonicalField.Compatible.down_up
#check @PhaseTwo.CanonicalField.linearize
#print axioms PhaseTwo.CanonicalField.linearize
#check @PhaseTwo.CanonicalField.linearize_tmul
#print axioms PhaseTwo.CanonicalField.linearize_tmul
#check @PhaseTwo.CanonicalField.Compatible.change
#print axioms PhaseTwo.CanonicalField.Compatible.change
#check @PhaseTwo.CanonicalField.Compatible.change_tmul
#print axioms PhaseTwo.CanonicalField.Compatible.change_tmul
#check @PhaseTwo.CanonicalField.Compatible.change_slice
#print axioms PhaseTwo.CanonicalField.Compatible.change_slice
#check @PhaseTwo.CanonicalField.Compatible.change_inj
#print axioms PhaseTwo.CanonicalField.Compatible.change_inj
#check @PhaseTwo.CanonicalField.Compatible.expansion
#print axioms PhaseTwo.CanonicalField.Compatible.expansion
#check @PhaseTwo.CanonicalField.Compatible.change_bijective
#print axioms PhaseTwo.CanonicalField.Compatible.change_bijective
#check @PhaseTwo.CanonicalField.Compatible.localEquiv
#print axioms PhaseTwo.CanonicalField.Compatible.localEquiv
#check @PhaseTwo.CanonicalField.Compatible.element
#print axioms PhaseTwo.CanonicalField.Compatible.element
#check @PhaseTwo.CanonicalField.Compatible.up_localMul
#print axioms PhaseTwo.CanonicalField.Compatible.up_localMul
#check @PhaseTwo.CanonicalField.Compatible.omegaUp
#print axioms PhaseTwo.CanonicalField.Compatible.omegaUp
#check @PhaseTwo.CanonicalField.Compatible.omega_eval
#print axioms PhaseTwo.CanonicalField.Compatible.omega_eval
#check @PhaseTwo.CanonicalField.Compatible.dual_ext
#print axioms PhaseTwo.CanonicalField.Compatible.dual_ext
#check @PhaseTwo.CanonicalField.Compatible.omega_injective
#print axioms PhaseTwo.CanonicalField.Compatible.omega_injective
#check @PhaseTwo.CanonicalField.Compatible.omegaUp_mul
#print axioms PhaseTwo.CanonicalField.Compatible.omegaUp_mul
#check @PhaseTwo.CanonicalField.Compatible.omegaAdd
#print axioms PhaseTwo.CanonicalField.Compatible.omegaAdd
#check @PhaseTwo.CanonicalField.Compatible.omega_scale
#print axioms PhaseTwo.CanonicalField.Compatible.omega_scale
#check @PhaseTwo.CanonicalField.Compatible.omegaChange
#print axioms PhaseTwo.CanonicalField.Compatible.omegaChange
#check @PhaseTwo.CanonicalField.Compatible.omegaChange_tmul
#print axioms PhaseTwo.CanonicalField.Compatible.omegaChange_tmul
#check @PhaseTwo.CanonicalField.tensor_injective
#print axioms PhaseTwo.CanonicalField.tensor_injective
#check @PhaseTwo.CanonicalField.decode
#print axioms PhaseTwo.CanonicalField.decode
#check @PhaseTwo.CanonicalField.decode_injective
#print axioms PhaseTwo.CanonicalField.decode_injective
#check @PhaseTwo.CanonicalField.decode_generator
#print axioms PhaseTwo.CanonicalField.decode_generator
#check @PhaseTwo.CanonicalField.rational_piece
#print axioms PhaseTwo.CanonicalField.rational_piece
#check @PhaseTwo.CanonicalField.coact_generator
#print axioms PhaseTwo.CanonicalField.coact_generator
#check @PhaseTwo.CanonicalField.rational_shift
#print axioms PhaseTwo.CanonicalField.rational_shift
#check @PhaseTwo.ABReview.Centralizes
#print axioms PhaseTwo.ABReview.Centralizes
#check @PhaseTwo.ABReview.IsCentralizer
#print axioms PhaseTwo.ABReview.IsCentralizer
#check @PhaseTwo.ABReview.centralizes_of_universal
#print axioms PhaseTwo.ABReview.centralizes_of_universal
#check @PhaseTwo.ABReview.centralizes_of_injective
#print axioms PhaseTwo.ABReview.centralizes_of_injective
#check @PhaseTwo.ABReview.IsCentralizer.closed
#print axioms PhaseTwo.ABReview.IsCentralizer.closed
#check @PhaseTwo.ABReview.centralizes_at_points
#print axioms PhaseTwo.ABReview.centralizes_at_points
#check @PhaseTwo.ABReview.closed_scalar
#print axioms PhaseTwo.ABReview.closed_scalar
#check @PhaseTwo.ABReview.centralizes_scalar
#print axioms PhaseTwo.ABReview.centralizes_scalar
#check @PhaseTwo.ABReview.IsCentralizer.scalar
#print axioms PhaseTwo.ABReview.IsCentralizer.scalar
#check @PhaseTwo.ABReview.TorusSubgroup
#print axioms PhaseTwo.ABReview.TorusSubgroup
#check @PhaseTwo.ABReview.torus_in_group
#print axioms PhaseTwo.ABReview.torus_in_group
#check @PhaseTwo.ABReview.IsCentralizer.levi
#print axioms PhaseTwo.ABReview.IsCentralizer.levi
#check @PhaseTwo.ABReview.IsCentralizer.geometric
#print axioms PhaseTwo.ABReview.IsCentralizer.geometric
#check @PhaseTwo.ABReview.restriction
#print axioms PhaseTwo.ABReview.restriction
#check @PhaseTwo.ABReview.HasSymbol
#print axioms PhaseTwo.ABReview.HasSymbol
#check @PhaseTwo.ABReview.residue
#print axioms PhaseTwo.ABReview.residue
#check @PhaseTwo.ABReview.residue_over
#print axioms PhaseTwo.ABReview.residue_over
#check @PhaseTwo.ABReview.lift_over
#print axioms PhaseTwo.ABReview.lift_over
#check @PhaseTwo.ABReview.HasSymbol.unique
#print axioms PhaseTwo.ABReview.HasSymbol.unique
#check @PhaseTwo.ABReview.hasSymbol_residue
#print axioms PhaseTwo.ABReview.hasSymbol_residue
#check @PhaseTwo.ABReview.unique_lift
#print axioms PhaseTwo.ABReview.unique_lift
#check @PhaseTwo.ABReview.unique_restriction
#print axioms PhaseTwo.ABReview.unique_restriction
#check @PhaseTwo.ABReview.self_levi
#print axioms PhaseTwo.ABReview.self_levi
#check @PhaseTwo.ABReview.splitting_iff
#print axioms PhaseTwo.ABReview.splitting_iff
#check @PhaseTwo.ABReview.splitting_bijective
#print axioms PhaseTwo.ABReview.splitting_bijective
#check @PhaseTwo.ABGeometric.points
#print axioms PhaseTwo.ABGeometric.points
#check @PhaseTwo.ABGeometric.extract
#print axioms PhaseTwo.ABGeometric.extract
#check @PhaseTwo.ABGeometric.detect
#print axioms PhaseTwo.ABGeometric.detect
#check @PhaseTwo.ABGeometric.specialize_map
#print axioms PhaseTwo.ABGeometric.specialize_map
#check @PhaseTwo.ABGeometric.test_iff
#print axioms PhaseTwo.ABGeometric.test_iff
#check @PhaseTwo.CanonicalField.decode_apply
#print axioms PhaseTwo.CanonicalField.decode_apply
#check @PhaseTwo.CanonicalField.decode_action
#print axioms PhaseTwo.CanonicalField.decode_action
#check @PhaseTwo.CanonicalField.decode_change
#print axioms PhaseTwo.CanonicalField.decode_change
#check @PhaseTwo.CanonicalField.change_injective
#print axioms PhaseTwo.CanonicalField.change_injective
#check @PhaseTwo.CanonicalField.geometric_action
#print axioms PhaseTwo.CanonicalField.geometric_action
#check @PhaseTwo.CanonicalField.geometric_unique
#print axioms PhaseTwo.CanonicalField.geometric_unique
#check @PhaseTwo.CanonicalField.coactChange
#print axioms PhaseTwo.CanonicalField.coactChange
#check @PhaseTwo.CanonicalField.coactChange_tmul
#print axioms PhaseTwo.CanonicalField.coactChange_tmul
#check @PhaseTwo.CanonicalField.coactChange_eval
#print axioms PhaseTwo.CanonicalField.coactChange_eval
#check @PhaseTwo.CanonicalField.coactChange_iff
#print axioms PhaseTwo.CanonicalField.coactChange_iff
#check @PhaseTwo.CanonicalField.ring_coactChange
#print axioms PhaseTwo.CanonicalField.ring_coactChange
#check @PhaseTwo.CanonicalField.ring_actionChange
#print axioms PhaseTwo.CanonicalField.ring_actionChange
#check @PhaseTwo.CanonicalField.coactChange_natural
#print axioms PhaseTwo.CanonicalField.coactChange_natural
#check @PhaseTwo.CanonicalField.geometric_coaction
#print axioms PhaseTwo.CanonicalField.geometric_coaction
#check @PhaseTwo.CanonicalField.liftPoint
#print axioms PhaseTwo.CanonicalField.liftPoint
#check @PhaseTwo.CanonicalField.liftPoint_inv
#print axioms PhaseTwo.CanonicalField.liftPoint_inv
#check @PhaseTwo.CanonicalField.scalar_action
#print axioms PhaseTwo.CanonicalField.scalar_action
#check @PhaseTwo.CanonicalField.up_action
#print axioms PhaseTwo.CanonicalField.up_action
#check @PhaseTwo.CanonicalField.Compatible.local_action
#print axioms PhaseTwo.CanonicalField.Compatible.local_action
#check @PhaseTwo.CanonicalField.Compatible.omega_base
#print axioms PhaseTwo.CanonicalField.Compatible.omega_base
#check @PhaseTwo.CanonicalField.Compatible.fixed_descend
#print axioms PhaseTwo.CanonicalField.Compatible.fixed_descend
#check @PhaseTwo.CanonicalField.Compatible.omegaDown
#print axioms PhaseTwo.CanonicalField.Compatible.omegaDown
#check @PhaseTwo.CanonicalField.Compatible.omega_down_up
#print axioms PhaseTwo.CanonicalField.Compatible.omega_down_up
#check @PhaseTwo.CanonicalField.Compatible.omega_slice
#print axioms PhaseTwo.CanonicalField.Compatible.omega_slice
#check @PhaseTwo.CanonicalField.Compatible.omegaChange_injective
#print axioms PhaseTwo.CanonicalField.Compatible.omegaChange_injective
#check @PhaseTwo.CanonicalField.Compatible.multipliers
#print axioms PhaseTwo.CanonicalField.Compatible.multipliers
#check @PhaseTwo.CanonicalField.Compatible.omegaChange_bijective
#print axioms PhaseTwo.CanonicalField.Compatible.omegaChange_bijective
#check @PhaseTwo.CanonicalField.Compatible.generates_descend
#print axioms PhaseTwo.CanonicalField.Compatible.generates_descend
#check @PhaseTwo.ABCanonical.equiv_one
#print axioms PhaseTwo.ABCanonical.equiv_one
#check @PhaseTwo.ABCanonical.generator_ne
#print axioms PhaseTwo.ABCanonical.generator_ne
#check @PhaseTwo.ABCanonical.unique_scalar
#print axioms PhaseTwo.ABCanonical.unique_scalar
#check @PhaseTwo.ABCanonical.scale
#print axioms PhaseTwo.ABCanonical.scale
#check @PhaseTwo.ABCanonical.generates_iff_ne
#print axioms PhaseTwo.ABCanonical.generates_iff_ne
#check @PhaseTwo.ABCanonical.vanishes
#print axioms PhaseTwo.ABCanonical.vanishes
#check @PhaseTwo.ABCanonical.generates_iff
#print axioms PhaseTwo.ABCanonical.generates_iff
#check @PhaseTwo.CanonicalField.Compatible.nonzero_down
#print axioms PhaseTwo.CanonicalField.Compatible.nonzero_down
#check @PhaseTwo.CanonicalField.Compatible.omega_ne
#print axioms PhaseTwo.CanonicalField.Compatible.omega_ne
#check @PhaseTwo.CanonicalField.Compatible.geometric_generator
#print axioms PhaseTwo.CanonicalField.Compatible.geometric_generator
#check @PhaseTwo.CanonicalField.Compatible.generator_exists
#print axioms PhaseTwo.CanonicalField.Compatible.generator_exists
#check @PhaseTwo.CanonicalField.fixed_of_generator
#print axioms PhaseTwo.CanonicalField.fixed_of_generator
#check @PhaseTwo.CanonicalField.Compatible.fixed_generator
#print axioms PhaseTwo.CanonicalField.Compatible.fixed_generator
#check @PhaseTwo.ABCanonical.trivial_test
#print axioms PhaseTwo.ABCanonical.trivial_test
#check @PhaseTwo.ABCanonical.unique_action
#print axioms PhaseTwo.ABCanonical.unique_action
#check @PhaseTwo.ABCanonical.fixed_line
#print axioms PhaseTwo.ABCanonical.fixed_line
#check @PhaseTwo.ABCanonical.Classification
#print axioms PhaseTwo.ABCanonical.Classification
#check @PhaseTwo.ABCanonical.classification
#print axioms PhaseTwo.ABCanonical.classification
#check @PhaseTwo.ABCanonical.connected
#print axioms PhaseTwo.ABCanonical.connected
#check @PhaseTwo.ABCanonical.theoremB_canonical
#print axioms PhaseTwo.ABCanonical.theoremB_canonical
#check @PhaseTwo.CanonicalField.ext_shift
#print axioms PhaseTwo.CanonicalField.ext_shift
#check @PhaseTwo.CanonicalField.ext_canonical
#print axioms PhaseTwo.CanonicalField.ext_canonical
#check @PhaseTwo.CanonicalField.generators_of_fixed
#print axioms PhaseTwo.CanonicalField.generators_of_fixed
#check @PhaseTwo.CanonicalField.ext_generators
#print axioms PhaseTwo.CanonicalField.ext_generators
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
