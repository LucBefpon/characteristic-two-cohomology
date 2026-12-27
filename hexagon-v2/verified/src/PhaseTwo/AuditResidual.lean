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
import PhaseTwo.RepHalf
import PhaseTwo.RepSimple
import PhaseTwo.RepBruhat
import PhaseTwo.RepTorus
import PhaseTwo.RepRegular
import PhaseTwo.RepHighest
import PhaseTwo.RepMinimum
import PhaseTwo.RepNormalizer
import PhaseTwo.RepDescent
import PhaseTwo.RepFace
import PhaseTwo.RepSubtorus
import PhaseTwo.RepMembership
import PhaseTwo.RepRadical
import PhaseTwo.RepLevi
import PhaseTwo.RepLifts
import PhaseTwo.RepOpen
import PhaseTwo.RepOrder
import PhaseTwo.RepRoots
import PhaseTwo.RepPosition
import PhaseTwo.RepGroup
import PhaseTwo.RepLie
import PhaseTwo.RepDensity
import PhaseTwo.RepConnected
import PhaseTwo.RepStabilizer
import PhaseTwo.RepFixedTorus
import PhaseTwo.RepAuxiliary
import PhaseTwo.RepMoving
import PhaseTwo.RepWeyl
import PhaseTwo.RepCascade
import PhaseTwo.RepCascadeImage
import PhaseTwo.RepRankTransport
import PhaseTwo.RepRank
import PhaseTwo.RepSigns
import PhaseTwo.RepDifferences
import PhaseTwo.RepCoefficient
import PhaseTwo.RepPairing
import PhaseTwo.RepDetected
import PhaseTwo.RepObstruction
import PhaseTwo.RepMovingPoint
import PhaseTwo.RepKernel
import PhaseTwo.OrbitModel
import PhaseTwo.OrbitImage
import PhaseTwo.OrbitPair
import PhaseTwo.OrbitOrder
import PhaseTwo.RepJoint
import PhaseTwo.RepJointDegree
import PhaseTwo.DefectGoodModel
import PhaseTwo.DefectGoodNormalization
import PhaseTwo.RepNormal
import PhaseTwo.RepIntegral
import PhaseTwo.GroundHomotopy
import PhaseTwo.NormalizeLift
import PhaseTwo.ResidualHopf
import PhaseTwo.ResidualWeight
import PhaseTwo.ResidualFrame
import PhaseTwo.ResidualRatios
import PhaseTwo.ResidualSection
import PhaseTwo.ResidualFinite
import PhaseTwo.ResidualReductive
import PhaseTwo.ResidualFactors
import PhaseTwo.ResidualIsogeny
import PhaseTwo.RepFixedRoot
import PhaseTwo.ResidualAnti
import PhaseTwo.ResidualBalanced
import PhaseTwo.ResidualSetup
import PhaseTwo.ResidualTangent
import PhaseTwo.ResidualNull
import PhaseTwo.Residual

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
#check @PhaseTwo.Rep.half_weight_pos
#print axioms PhaseTwo.Rep.half_weight_pos
#check @PhaseTwo.Rep.half_le_plus
#print axioms PhaseTwo.Rep.half_le_plus
#check @PhaseTwo.Rep.wall
#print axioms PhaseTwo.Rep.wall
#check @PhaseTwo.Rep.wall_zero
#print axioms PhaseTwo.Rep.wall_zero
#check @PhaseTwo.Rep.wall_pos
#print axioms PhaseTwo.Rep.wall_pos
#check @PhaseTwo.Rep.wall_half
#print axioms PhaseTwo.Rep.wall_half
#check @PhaseTwo.Rep.reverse_rising
#print axioms PhaseTwo.Rep.reverse_rising
#check @PhaseTwo.Rep.parameter_fixed
#print axioms PhaseTwo.Rep.parameter_fixed
#check @PhaseTwo.Rep.reflection_fixed
#print axioms PhaseTwo.Rep.reflection_fixed
#check @PhaseTwo.Rep.wall_factor
#print axioms PhaseTwo.Rep.wall_factor
#check @PhaseTwo.Rep.simple_right
#print axioms PhaseTwo.Rep.simple_right
#check @PhaseTwo.Rep.reflEquiv
#print axioms PhaseTwo.Rep.reflEquiv
#check @PhaseTwo.Rep.Cell
#print axioms PhaseTwo.Rep.Cell
#check @PhaseTwo.Rep.cell_one
#print axioms PhaseTwo.Rep.cell_one
#check @PhaseTwo.Rep.Cell.right
#print axioms PhaseTwo.Rep.Cell.right
#check @PhaseTwo.Rep.moved_root
#print axioms PhaseTwo.Rep.moved_root
#check @PhaseTwo.Rep.moved_positive
#print axioms PhaseTwo.Rep.moved_positive
#check @PhaseTwo.Rep.gauss_cross
#print axioms PhaseTwo.Rep.gauss_cross
#check @PhaseTwo.Rep.cell_simple
#print axioms PhaseTwo.Rep.cell_simple
#check @PhaseTwo.Rep.cellStabilizer
#print axioms PhaseTwo.Rep.cellStabilizer
#check @PhaseTwo.Rep.plus_stabilizes
#print axioms PhaseTwo.Rep.plus_stabilizes
#check @PhaseTwo.Rep.bruhat
#print axioms PhaseTwo.Rep.bruhat
#check @PhaseTwo.Rep.opposite_constant
#print axioms PhaseTwo.Rep.opposite_constant
#check @PhaseTwo.Rep.fixed_cell
#print axioms PhaseTwo.Rep.fixed_cell
#check @PhaseTwo.Rep.fixed_regular
#print axioms PhaseTwo.Rep.fixed_regular
#check @PhaseTwo.Rep.regular_line
#print axioms PhaseTwo.Rep.regular_line
#check @PhaseTwo.Rep.torus_of_id
#print axioms PhaseTwo.Rep.torus_of_id
#check @PhaseTwo.Rep.normalizer_compare
#print axioms PhaseTwo.Rep.normalizer_compare
#check @PhaseTwo.Rep.signed_pair
#print axioms PhaseTwo.Rep.signed_pair
#check @PhaseTwo.Rep.negative_pair
#print axioms PhaseTwo.Rep.negative_pair
#check @PhaseTwo.Rep.sum_regular
#print axioms PhaseTwo.Rep.sum_regular
#check @PhaseTwo.Rep.preserves_pos_id
#print axioms PhaseTwo.Rep.preserves_pos_id
#check @PhaseTwo.Rep.sum_stabilizer
#print axioms PhaseTwo.Rep.sum_stabilizer
#check @PhaseTwo.Rep.sum_injective
#print axioms PhaseTwo.Rep.sum_injective
#check @PhaseTwo.Rep.LowestAt
#print axioms PhaseTwo.Rep.LowestAt
#check @PhaseTwo.Rep.LowestAt.unique
#print axioms PhaseTwo.Rep.LowestAt.unique
#check @PhaseTwo.Rep.LowestAt.pure
#print axioms PhaseTwo.Rep.LowestAt.pure
#check @PhaseTwo.Rep.act_ne
#print axioms PhaseTwo.Rep.act_ne
#check @PhaseTwo.Rep.exists_highest
#print axioms PhaseTwo.Rep.exists_highest
#check @PhaseTwo.Rep.highest_plus
#print axioms PhaseTwo.Rep.highest_plus
#check @PhaseTwo.Rep.plus_lowest
#print axioms PhaseTwo.Rep.plus_lowest
#check @PhaseTwo.Rep.minus_bound
#print axioms PhaseTwo.Rep.minus_bound
#check @PhaseTwo.Rep.cell_lowest
#print axioms PhaseTwo.Rep.cell_lowest
#check @PhaseTwo.Rep.highest_detects_plus
#print axioms PhaseTwo.Rep.highest_detects_plus
#check @PhaseTwo.Rep.minimum_realized
#print axioms PhaseTwo.Rep.minimum_realized
#check @PhaseTwo.Rep.conjugate_inv
#print axioms PhaseTwo.Rep.conjugate_inv
#check @PhaseTwo.Rep.shift_cell
#print axioms PhaseTwo.Rep.shift_cell
#check @PhaseTwo.Rep.minimum_cell
#print axioms PhaseTwo.Rep.minimum_cell
#check @PhaseTwo.Rep.inverse_action
#print axioms PhaseTwo.Rep.inverse_action
#check @PhaseTwo.Rep.opposite_minimal
#print axioms PhaseTwo.Rep.opposite_minimal
#check @PhaseTwo.Rep.implements_mul_torus
#print axioms PhaseTwo.Rep.implements_mul_torus
#check @PhaseTwo.Rep.MinimalHeight
#print axioms PhaseTwo.Rep.MinimalHeight
#check @PhaseTwo.Rep.minimal_factor_torus
#print axioms PhaseTwo.Rep.minimal_factor_torus
#check @PhaseTwo.Rep.minimal_normalizer
#print axioms PhaseTwo.Rep.minimal_normalizer
#check @PhaseTwo.Rep.conjugate_normalizer
#print axioms PhaseTwo.Rep.conjugate_normalizer
#check @PhaseTwo.Rep.refl_apply
#print axioms PhaseTwo.Rep.refl_apply
#check @PhaseTwo.Rep.right_increases
#print axioms PhaseTwo.Rep.right_increases
#check @PhaseTwo.Rep.left_increases
#print axioms PhaseTwo.Rep.left_increases
#check @PhaseTwo.Rep.action_involutive
#print axioms PhaseTwo.Rep.action_involutive
#check @PhaseTwo.Rep.conjugation_increases
#print axioms PhaseTwo.Rep.conjugation_increases
#check @PhaseTwo.Rep.maximal_normalizer
#print axioms PhaseTwo.Rep.maximal_normalizer
#check @PhaseTwo.Rep.root_induction
#print axioms PhaseTwo.Rep.root_induction
#check @PhaseTwo.Rep.DominantCochar
#print axioms PhaseTwo.Rep.DominantCochar
#check @PhaseTwo.Rep.Preserves
#print axioms PhaseTwo.Rep.Preserves
#check @PhaseTwo.Rep.OppositeOn
#print axioms PhaseTwo.Rep.OppositeOn
#check @PhaseTwo.Rep.face
#print axioms PhaseTwo.Rep.face
#check @PhaseTwo.Rep.face_apply
#print axioms PhaseTwo.Rep.face_apply
#check @PhaseTwo.Rep.face_fixed
#print axioms PhaseTwo.Rep.face_fixed
#check @PhaseTwo.Rep.face_roots
#print axioms PhaseTwo.Rep.face_roots
#check @PhaseTwo.Rep.standard_position
#print axioms PhaseTwo.Rep.standard_position
#check @PhaseTwo.Rep.pairing_quotient
#print axioms PhaseTwo.Rep.pairing_quotient
#check @PhaseTwo.Rep.subtorus
#print axioms PhaseTwo.Rep.subtorus
#check @PhaseTwo.Rep.subtorus_at
#print axioms PhaseTwo.Rep.subtorus_at
#check @PhaseTwo.Rep.torus_subcentral
#print axioms PhaseTwo.Rep.torus_subcentral
#check @PhaseTwo.Rep.line_subcentral
#print axioms PhaseTwo.Rep.line_subcentral
#check @PhaseTwo.Rep.reflection_subcentral
#print axioms PhaseTwo.Rep.reflection_subcentral
#check @PhaseTwo.Rep.central_ad
#print axioms PhaseTwo.Rep.central_ad
#check @PhaseTwo.Rep.subcentral_weight
#print axioms PhaseTwo.Rep.subcentral_weight
#check @PhaseTwo.Rep.positives_of_simple
#print axioms PhaseTwo.Rep.positives_of_simple
#check @PhaseTwo.Rep.descent_perpendicular
#print axioms PhaseTwo.Rep.descent_perpendicular
#check @PhaseTwo.Rep.reflection_preserves
#print axioms PhaseTwo.Rep.reflection_preserves
#check @PhaseTwo.Rep.normalizer_in
#print axioms PhaseTwo.Rep.normalizer_in
#check @PhaseTwo.Rep.normalizer_subcentral
#print axioms PhaseTwo.Rep.normalizer_subcentral
#check @PhaseTwo.Rep.unipotent_product
#print axioms PhaseTwo.Rep.unipotent_product
#check @PhaseTwo.Rep.normalized_ad
#print axioms PhaseTwo.Rep.normalized_ad
#check @PhaseTwo.Rep.reflection_normalizes_product
#print axioms PhaseTwo.Rep.reflection_normalizes_product
#check @PhaseTwo.Rep.radical_parameter
#print axioms PhaseTwo.Rep.radical_parameter
#check @PhaseTwo.Rep.radical_impossible
#print axioms PhaseTwo.Rep.radical_impossible
#check @PhaseTwo.Rep.central_no_radical
#print axioms PhaseTwo.Rep.central_no_radical
#check @PhaseTwo.Rep.central_closed
#print axioms PhaseTwo.Rep.central_closed
#check @PhaseTwo.Rep.central_isLevi
#print axioms PhaseTwo.Rep.central_isLevi
#check @PhaseTwo.Rep.image_normal
#print axioms PhaseTwo.Rep.image_normal
#check @PhaseTwo.Rep.image_unipotent
#print axioms PhaseTwo.Rep.image_unipotent
#check @PhaseTwo.Rep.central_reductive
#print axioms PhaseTwo.Rep.central_reductive
#check @PhaseTwo.Rep.inherited_maximal
#print axioms PhaseTwo.Rep.inherited_maximal
#check @PhaseTwo.Rep.torus_square_injective
#print axioms PhaseTwo.Rep.torus_square_injective
#check @PhaseTwo.Rep.conjugate_lifts_by_torus
#print axioms PhaseTwo.Rep.conjugate_lifts_by_torus
#check @PhaseTwo.Rep.conjugate_lifts
#print axioms PhaseTwo.Rep.conjugate_lifts
#check @PhaseTwo.Rep.cascade_implements
#print axioms PhaseTwo.Rep.cascade_implements
#check @PhaseTwo.Rep.conjugate_cascade
#print axioms PhaseTwo.Rep.conjugate_cascade
#check @PhaseTwo.Rep.OpenAt
#print axioms PhaseTwo.Rep.OpenAt
#check @PhaseTwo.Rep.same_cell_orbit
#print axioms PhaseTwo.Rep.same_cell_orbit
#check @PhaseTwo.Rep.open_at_minimum
#print axioms PhaseTwo.Rep.open_at_minimum
#check @PhaseTwo.Rep.exists_open_normalizer
#print axioms PhaseTwo.Rep.exists_open_normalizer
#check @PhaseTwo.Rep.refine_order
#print axioms PhaseTwo.Rep.refine_order
#check @PhaseTwo.Rep.ordered_line
#print axioms PhaseTwo.Rep.ordered_line
#check @PhaseTwo.Rep.inherited_chamber
#print axioms PhaseTwo.Rep.inherited_chamber
#check @PhaseTwo.Rep.inherited_regular
#print axioms PhaseTwo.Rep.inherited_regular
#check @PhaseTwo.Rep.subcentral_weights
#print axioms PhaseTwo.Rep.subcentral_weights
#check @PhaseTwo.Rep.negated_iff
#print axioms PhaseTwo.Rep.negated_iff
#check @PhaseTwo.Rep.inherited_implementation
#print axioms PhaseTwo.Rep.inherited_implementation
#check @PhaseTwo.Rep.RootPosition
#print axioms PhaseTwo.Rep.RootPosition
#check @PhaseTwo.Rep.standard_signs
#print axioms PhaseTwo.Rep.standard_signs
#check @PhaseTwo.Rep.central_position
#print axioms PhaseTwo.Rep.central_position
#check @PhaseTwo.Rep.RootPosition.implements
#print axioms PhaseTwo.Rep.RootPosition.implements
#check @PhaseTwo.Rep.group_representative_at
#print axioms PhaseTwo.Rep.group_representative_at
#check @PhaseTwo.Rep.group_representative
#print axioms PhaseTwo.Rep.group_representative
#check @PhaseTwo.Rep.exp_cascade_conjugate
#print axioms PhaseTwo.Rep.exp_cascade_conjugate
#check @PhaseTwo.Rep.lieImage
#print axioms PhaseTwo.Rep.lieImage
#check @PhaseTwo.Rep.lie_from_group
#print axioms PhaseTwo.Rep.lie_from_group
#check @PhaseTwo.Rep.lie_representative_at
#print axioms PhaseTwo.Rep.lie_representative_at
#check @PhaseTwo.Rep.lie_representative
#print axioms PhaseTwo.Rep.lie_representative
#check @PhaseTwo.Rep.scalable
#print axioms PhaseTwo.Rep.scalable
#check @PhaseTwo.Rep.conjugation_eval
#print axioms PhaseTwo.Rep.conjugation_eval
#check @PhaseTwo.Rep.dense_of_open
#print axioms PhaseTwo.Rep.dense_of_open
#check @PhaseTwo.Rep.group_borel_dense
#print axioms PhaseTwo.Rep.group_borel_dense
#check @PhaseTwo.Rep.tr_pair
#print axioms PhaseTwo.Rep.tr_pair
#check @PhaseTwo.Rep.borel_dense
#print axioms PhaseTwo.Rep.borel_dense
#check @PhaseTwo.Rep.dense_neutral_product
#print axioms PhaseTwo.Rep.dense_neutral_product
#check @PhaseTwo.Rep.connected_of_dense
#print axioms PhaseTwo.Rep.connected_of_dense
#check @PhaseTwo.Rep.centralizer_product_dense
#print axioms PhaseTwo.Rep.centralizer_product_dense
#check @PhaseTwo.Rep.fixed_iff
#print axioms PhaseTwo.Rep.fixed_iff
#check @PhaseTwo.Rep.conjugated_torus
#print axioms PhaseTwo.Rep.conjugated_torus
#check @PhaseTwo.Rep.split_centralizer
#print axioms PhaseTwo.Rep.split_centralizer
#check @PhaseTwo.Rep.torus_in_component
#print axioms PhaseTwo.Rep.torus_in_component
#check @PhaseTwo.Rep.fixed_torus
#print axioms PhaseTwo.Rep.fixed_torus
#check @PhaseTwo.Rep.moving_group
#print axioms PhaseTwo.Rep.moving_group
#check @PhaseTwo.Rep.norm_quotient
#print axioms PhaseTwo.Rep.norm_quotient
#check @PhaseTwo.Rep.fixed_quotient
#print axioms PhaseTwo.Rep.fixed_quotient
#check @PhaseTwo.Rep.fixed_direction
#print axioms PhaseTwo.Rep.fixed_direction
#check @PhaseTwo.Rep.normalized_moving
#print axioms PhaseTwo.Rep.normalized_moving
#check @PhaseTwo.Rep.fixed_position
#print axioms PhaseTwo.Rep.fixed_position
#check @PhaseTwo.Rep.moving_data
#print axioms PhaseTwo.Rep.moving_data
#check @PhaseTwo.Rep.normalizer_reflections
#print axioms PhaseTwo.Rep.normalizer_reflections
#check @PhaseTwo.Rep.weyl_of_normalizer
#print axioms PhaseTwo.Rep.weyl_of_normalizer
#check @PhaseTwo.Rep.levi_pair
#print axioms PhaseTwo.Rep.levi_pair
#check @PhaseTwo.Rep.levi_cascade
#print axioms PhaseTwo.Rep.levi_cascade
#check @PhaseTwo.Rep.cascade_push
#print axioms PhaseTwo.Rep.cascade_push
#check @PhaseTwo.Rep.embedded_weight
#print axioms PhaseTwo.Rep.embedded_weight
#check @PhaseTwo.Rep.embedded_cascade
#print axioms PhaseTwo.Rep.embedded_cascade
#check @PhaseTwo.Rep.same_rank_conjugate
#print axioms PhaseTwo.Rep.same_rank_conjugate
#check @PhaseTwo.Rep.cone_rank_conjugate
#print axioms PhaseTwo.Rep.cone_rank_conjugate
#check @PhaseTwo.Rep.involution_rank_conjugate
#print axioms PhaseTwo.Rep.involution_rank_conjugate
#check @PhaseTwo.Rep.rank_at_levi
#print axioms PhaseTwo.Rep.rank_at_levi
#check @PhaseTwo.Rep.orbit_differential_formula
#print axioms PhaseTwo.Rep.orbit_differential_formula
#check @PhaseTwo.Rep.orbit_differential_rank
#print axioms PhaseTwo.Rep.orbit_differential_rank
#check @PhaseTwo.Rep.moved_negative
#print axioms PhaseTwo.Rep.moved_negative
#check @PhaseTwo.Rep.fixed_parameter_weight
#print axioms PhaseTwo.Rep.fixed_parameter_weight
#check @PhaseTwo.Rep.minimal_commutes
#print axioms PhaseTwo.Rep.minimal_commutes
#check @PhaseTwo.Rep.minimal_signs
#print axioms PhaseTwo.Rep.minimal_signs
#check @PhaseTwo.Rep.fixed_pair
#print axioms PhaseTwo.Rep.fixed_pair
#check @PhaseTwo.Rep.moved_pair
#print axioms PhaseTwo.Rep.moved_pair
#check @PhaseTwo.Rep.dominant_differences
#print axioms PhaseTwo.Rep.dominant_differences
#check @PhaseTwo.Rep.highest_normalizer_weight
#print axioms PhaseTwo.Rep.highest_normalizer_weight
#check @PhaseTwo.Rep.dominant_reversed
#print axioms PhaseTwo.Rep.dominant_reversed
#check @PhaseTwo.Rep.fixed_coefficient
#print axioms PhaseTwo.Rep.fixed_coefficient
#check @PhaseTwo.Rep.fixed_to_cup
#print axioms PhaseTwo.Rep.fixed_to_cup
#check @PhaseTwo.Rep.fixed_to_cup_eval
#print axioms PhaseTwo.Rep.fixed_to_cup_eval
#check @PhaseTwo.Rep.cup_point_ext
#print axioms PhaseTwo.Rep.cup_point_ext
#check @PhaseTwo.Rep.fixed_to_cup_act
#print axioms PhaseTwo.Rep.fixed_to_cup_act
#check @PhaseTwo.Rep.detected_line
#print axioms PhaseTwo.Rep.detected_line
#check @PhaseTwo.Rep.torus_detected
#print axioms PhaseTwo.Rep.torus_detected
#check @PhaseTwo.Rep.exists_open_pair
#print axioms PhaseTwo.Rep.exists_open_pair
#check @PhaseTwo.Rep.exists_detected
#print axioms PhaseTwo.Rep.exists_detected
#check @PhaseTwo.Rep.exists_covered
#print axioms PhaseTwo.Rep.exists_covered
#check @PhaseTwo.Rep.minimal_omega_empty
#print axioms PhaseTwo.Rep.minimal_omega_empty
#check @PhaseTwo.Rep.exists_unobstructed
#print axioms PhaseTwo.Rep.exists_unobstructed
#check @PhaseTwo.Rep.tr_mul
#print axioms PhaseTwo.Rep.tr_mul
#check @PhaseTwo.Rep.tr_cancel
#print axioms PhaseTwo.Rep.tr_cancel
#check @PhaseTwo.Rep.moving_dense
#print axioms PhaseTwo.Rep.moving_dense
#check @PhaseTwo.Rep.dense_levi_lift
#print axioms PhaseTwo.Rep.dense_levi_lift
#check @PhaseTwo.Rep.moving_point
#print axioms PhaseTwo.Rep.moving_point
#check @PhaseTwo.Rep.paired_kernel_dimension
#print axioms PhaseTwo.Rep.paired_kernel_dimension
#check @PhaseTwo.Rep.mem_diff_kernel
#print axioms PhaseTwo.Rep.mem_diff_kernel
#check @PhaseTwo.Rep.fixes_kernel_iff_eq
#print axioms PhaseTwo.Rep.fixes_kernel_iff_eq
#check @PhaseTwo.Rep.fixes_kernel_iff_reverse
#print axioms PhaseTwo.Rep.fixes_kernel_iff_reverse
#check @PhaseTwo.Rep.fixes_kernel_tr
#print axioms PhaseTwo.Rep.fixes_kernel_tr
#check @PhaseTwo.Rep.tangent_bracket
#print axioms PhaseTwo.Rep.tangent_bracket
#check @PhaseTwo.Rep.fixes_kernel_descend
#print axioms PhaseTwo.Rep.fixes_kernel_descend
#check @PhaseTwo.Rep.fixes_kernel_range
#print axioms PhaseTwo.Rep.fixes_kernel_range
#check @PhaseTwo.Orbit.Model
#print axioms PhaseTwo.Orbit.Model
#check @PhaseTwo.Orbit.compare_pull
#print axioms PhaseTwo.Orbit.compare_pull
#check @PhaseTwo.Orbit.Model.stabilizer
#print axioms PhaseTwo.Orbit.Model.stabilizer
#check @PhaseTwo.Orbit.Model.ker
#print axioms PhaseTwo.Orbit.Model.ker
#check @PhaseTwo.Orbit.ideal
#print axioms PhaseTwo.Orbit.ideal
#check @PhaseTwo.Orbit.Closed
#print axioms PhaseTwo.Orbit.Closed
#check @PhaseTwo.Orbit.res
#print axioms PhaseTwo.Orbit.res
#check @PhaseTwo.Orbit.res_zero
#print axioms PhaseTwo.Orbit.res_zero
#check @PhaseTwo.Orbit.res_surj
#print axioms PhaseTwo.Orbit.res_surj
#check @PhaseTwo.Orbit.point
#print axioms PhaseTwo.Orbit.point
#check @PhaseTwo.Orbit.point_res
#print axioms PhaseTwo.Orbit.point_res
#check @PhaseTwo.Orbit.action_exists
#print axioms PhaseTwo.Orbit.action_exists
#check @PhaseTwo.Orbit.action
#print axioms PhaseTwo.Orbit.action
#check @PhaseTwo.Orbit.model
#print axioms PhaseTwo.Orbit.model
#check @PhaseTwo.Orbit.cone_model
#print axioms PhaseTwo.Orbit.cone_model
#check @PhaseTwo.Orbit.Full
#print axioms PhaseTwo.Orbit.Full
#check @PhaseTwo.Orbit.translate_pull
#print axioms PhaseTwo.Orbit.translate_pull
#check @PhaseTwo.Orbit.translate_conj
#print axioms PhaseTwo.Orbit.translate_conj
#check @PhaseTwo.Orbit.Full.of_translate
#print axioms PhaseTwo.Orbit.Full.of_translate
#check @PhaseTwo.Orbit.Chain
#print axioms PhaseTwo.Orbit.Chain
#check @PhaseTwo.Orbit.Model.bounds
#print axioms PhaseTwo.Orbit.Model.bounds
#check @PhaseTwo.Orbit.Model.chain
#print axioms PhaseTwo.Orbit.Model.chain
#check @PhaseTwo.Orbit.Model.lifts
#print axioms PhaseTwo.Orbit.Model.lifts
#check @PhaseTwo.Orbit.Model.lie_restriction
#print axioms PhaseTwo.Orbit.Model.lie_restriction
#check @PhaseTwo.Orbit.Model.full_of_row
#print axioms PhaseTwo.Orbit.Model.full_of_row
#check @PhaseTwo.Orbit.atE
#print axioms PhaseTwo.Orbit.atE
#check @PhaseTwo.Orbit.groupPull
#print axioms PhaseTwo.Orbit.groupPull
#check @PhaseTwo.Orbit.groupPull_apply
#print axioms PhaseTwo.Orbit.groupPull_apply
#check @PhaseTwo.Orbit.pull_pair
#print axioms PhaseTwo.Orbit.pull_pair
#check @PhaseTwo.Orbit.stabilizer_pair
#print axioms PhaseTwo.Orbit.stabilizer_pair
#check @PhaseTwo.Orbit.group_full
#print axioms PhaseTwo.Orbit.group_full
#check @PhaseTwo.Orbit.cone_full_of_covered
#print axioms PhaseTwo.Orbit.cone_full_of_covered
#check @PhaseTwo.Orbit.cone_full_of_move
#print axioms PhaseTwo.Orbit.cone_full_of_move
#check @PhaseTwo.Orbit.groupIdeal
#print axioms PhaseTwo.Orbit.groupIdeal
#check @PhaseTwo.Orbit.GroupCoord
#print axioms PhaseTwo.Orbit.GroupCoord
#check @PhaseTwo.Orbit.groupRes
#print axioms PhaseTwo.Orbit.groupRes
#check @PhaseTwo.Orbit.groupAction
#print axioms PhaseTwo.Orbit.groupAction
#check @PhaseTwo.Orbit.groupPoint
#print axioms PhaseTwo.Orbit.groupPoint
#check @PhaseTwo.Orbit.group_model
#print axioms PhaseTwo.Orbit.group_model
#check @PhaseTwo.Orbit.groupIdeal_prime
#print axioms PhaseTwo.Orbit.groupIdeal_prime
#check @PhaseTwo.Orbit.groupRes_zero
#print axioms PhaseTwo.Orbit.groupRes_zero
#check @PhaseTwo.Orbit.stabilizer_close
#print axioms PhaseTwo.Orbit.stabilizer_close
#check @PhaseTwo.Orbit.cone_full
#print axioms PhaseTwo.Orbit.cone_full
#check @PhaseTwo.Orbit.restriction_and_images
#print axioms PhaseTwo.Orbit.restriction_and_images
#check @PhaseTwo.Orbit.coneIdeal
#print axioms PhaseTwo.Orbit.coneIdeal
#check @PhaseTwo.Orbit.coneIdeal_mem
#print axioms PhaseTwo.Orbit.coneIdeal_mem
#check @PhaseTwo.Orbit.coneIdeal_prime
#print axioms PhaseTwo.Orbit.coneIdeal_prime
#check @PhaseTwo.Orbit.eval_pair_mem
#print axioms PhaseTwo.Orbit.eval_pair_mem
#check @PhaseTwo.Orbit.psiIdeal_eq
#print axioms PhaseTwo.Orbit.psiIdeal_eq
#check @PhaseTwo.Orbit.pair_locus
#print axioms PhaseTwo.Orbit.pair_locus
#check @PhaseTwo.Orbit.inclusion_iff
#print axioms PhaseTwo.Orbit.inclusion_iff
#check @PhaseTwo.Orbit.groupClosures
#print axioms PhaseTwo.Orbit.groupClosures
#check @PhaseTwo.Orbit.group_mem
#print axioms PhaseTwo.Orbit.group_mem
#check @PhaseTwo.Orbit.order
#print axioms PhaseTwo.Orbit.order
#check @PhaseTwo.Orbit.order_apply
#print axioms PhaseTwo.Orbit.order_apply
#check @PhaseTwo.Orbit.stable
#print axioms PhaseTwo.Orbit.stable
#check @PhaseTwo.Rep.joint_generated
#print axioms PhaseTwo.Rep.joint_generated
#check @PhaseTwo.Rep.equivariant_leg
#print axioms PhaseTwo.Rep.equivariant_leg
#check @PhaseTwo.Rep.joint_projections
#print axioms PhaseTwo.Rep.joint_projections
#check @PhaseTwo.Rep.orbit_separates
#print axioms PhaseTwo.Rep.orbit_separates
#check @PhaseTwo.Rep.leg_injective
#print axioms PhaseTwo.Rep.leg_injective
#check @PhaseTwo.Rep.leg_first_image
#print axioms PhaseTwo.Rep.leg_first_image
#check @PhaseTwo.Rep.leg_degree
#print axioms PhaseTwo.Rep.leg_degree
#check @PhaseTwo.DefectGood.stationary
#print axioms PhaseTwo.DefectGood.stationary
#check @PhaseTwo.DefectGood.stationary_normal
#print axioms PhaseTwo.DefectGood.stationary_normal
#check @PhaseTwo.DefectGood.stationary_action_exists
#print axioms PhaseTwo.DefectGood.stationary_action_exists
#check @PhaseTwo.DefectGood.stationaryAction
#print axioms PhaseTwo.DefectGood.stationaryAction
#check @PhaseTwo.DefectGood.stationary_equivariant
#print axioms PhaseTwo.DefectGood.stationary_equivariant
#check @PhaseTwo.DefectGood.stationary_act
#print axioms PhaseTwo.DefectGood.stationary_act
#check @PhaseTwo.DefectGood.stationary_orbit
#print axioms PhaseTwo.DefectGood.stationary_orbit
#check @PhaseTwo.DefectGood.model
#print axioms PhaseTwo.DefectGood.model
#check @PhaseTwo.DefectGood.modelAction
#print axioms PhaseTwo.DefectGood.modelAction
#check @PhaseTwo.DefectGood.modelPoint
#print axioms PhaseTwo.DefectGood.modelPoint
#check @PhaseTwo.DefectGood.orbit_mem_model
#print axioms PhaseTwo.DefectGood.orbit_mem_model
#check @PhaseTwo.DefectGood.inclusion
#print axioms PhaseTwo.DefectGood.inclusion
#check @PhaseTwo.DefectGood.inclusion_equivariant
#print axioms PhaseTwo.DefectGood.inclusion_equivariant
#check @PhaseTwo.DefectGood.model_kernel
#print axioms PhaseTwo.DefectGood.model_kernel
#check @PhaseTwo.DefectGood.model_rank
#print axioms PhaseTwo.DefectGood.model_rank
#check @PhaseTwo.DefectGood.model_squares
#print axioms PhaseTwo.DefectGood.model_squares
#check @PhaseTwo.DefectGood.model_finite
#print axioms PhaseTwo.DefectGood.model_finite
#check @PhaseTwo.DefectGood.model_invariants
#print axioms PhaseTwo.DefectGood.model_invariants
#check @PhaseTwo.DefectGood.model_degree
#print axioms PhaseTwo.DefectGood.model_degree
#check @PhaseTwo.DefectGood.model_normalizes
#print axioms PhaseTwo.DefectGood.model_normalizes
#check @PhaseTwo.Rep.finite_of_squares
#print axioms PhaseTwo.Rep.finite_of_squares
#check @PhaseTwo.Rep.chain_normalizes
#print axioms PhaseTwo.Rep.chain_normalizes
#check @PhaseTwo.Rep.normalization_equiv
#print axioms PhaseTwo.Rep.normalization_equiv
#check @PhaseTwo.Rep.normalization_squares
#print axioms PhaseTwo.Rep.normalization_squares
#check @PhaseTwo.Rep.chain_squares
#print axioms PhaseTwo.Rep.chain_squares
#check @PhaseTwo.Ground.extended_ext
#print axioms PhaseTwo.Ground.extended_ext
#check @PhaseTwo.Ground.homotopy_scalar
#print axioms PhaseTwo.Ground.homotopy_scalar
#check @PhaseTwo.Normalize.lift_unique
#print axioms PhaseTwo.Normalize.lift_unique
#check @PhaseTwo.Normalize.lift_square
#print axioms PhaseTwo.Normalize.lift_square
#check @PhaseTwo.Normalize.lift_fraction
#print axioms PhaseTwo.Normalize.lift_fraction
#check @PhaseTwo.Normalize.contract
#print axioms PhaseTwo.Normalize.contract
#check @PhaseTwo.Residual.translate
#print axioms PhaseTwo.Residual.translate
#check @PhaseTwo.Residual.invariant_iff
#print axioms PhaseTwo.Residual.invariant_iff
#check @PhaseTwo.Residual.inv_mem
#print axioms PhaseTwo.Residual.inv_mem
#check @PhaseTwo.Residual.left_fixed
#print axioms PhaseTwo.Residual.left_fixed
#check @PhaseTwo.Residual.right_fixed
#print axioms PhaseTwo.Residual.right_fixed
#check @PhaseTwo.Residual.projected
#print axioms PhaseTwo.Residual.projected
#check @PhaseTwo.Residual.delta_mem
#print axioms PhaseTwo.Residual.delta_mem
#check @PhaseTwo.Residual.delta
#print axioms PhaseTwo.Residual.delta
#check @PhaseTwo.Residual.delta_spec
#print axioms PhaseTwo.Residual.delta_spec
#check @PhaseTwo.Residual.quotientGroup
#print axioms PhaseTwo.Residual.quotientGroup
#check @PhaseTwo.Residual.projection
#print axioms PhaseTwo.Residual.projection
#check @PhaseTwo.Residual.Weight
#print axioms PhaseTwo.Residual.Weight
#check @PhaseTwo.Residual.split
#print axioms PhaseTwo.Residual.split
#check @PhaseTwo.Residual.weight_component
#print axioms PhaseTwo.Residual.weight_component
#check @PhaseTwo.Residual.Weight.test
#print axioms PhaseTwo.Residual.Weight.test
#check @PhaseTwo.Residual.Weight.mul
#print axioms PhaseTwo.Residual.Weight.mul
#check @PhaseTwo.Residual.Weight.pow
#print axioms PhaseTwo.Residual.Weight.pow
#check @PhaseTwo.Residual.weight_one
#print axioms PhaseTwo.Residual.weight_one
#check @PhaseTwo.Residual.zero_iff
#print axioms PhaseTwo.Residual.zero_iff
#check @PhaseTwo.Residual.Weight.cancel
#print axioms PhaseTwo.Residual.Weight.cancel
#check @PhaseTwo.Residual.homogeneous
#print axioms PhaseTwo.Residual.homogeneous
#check @PhaseTwo.Residual.reynolds
#print axioms PhaseTwo.Residual.reynolds
#check @PhaseTwo.Residual.Weight.inv
#print axioms PhaseTwo.Residual.Weight.inv
#check @PhaseTwo.Residual.torus_central
#print axioms PhaseTwo.Residual.torus_central
#check @PhaseTwo.Residual.Weight.prod
#print axioms PhaseTwo.Residual.Weight.prod
#check @PhaseTwo.Residual.Frame
#print axioms PhaseTwo.Residual.Frame
#check @PhaseTwo.Residual.frame_exists
#print axioms PhaseTwo.Residual.frame_exists
#check @PhaseTwo.Residual.Frame.pair
#print axioms PhaseTwo.Residual.Frame.pair
#check @PhaseTwo.Residual.Frame.disc
#print axioms PhaseTwo.Residual.Frame.disc
#check @PhaseTwo.Residual.Frame.pair_one
#print axioms PhaseTwo.Residual.Frame.pair_one
#check @PhaseTwo.Residual.Frame.disc_one
#print axioms PhaseTwo.Residual.Frame.disc_one
#check @PhaseTwo.Residual.Frame.units
#print axioms PhaseTwo.Residual.Frame.units
#check @PhaseTwo.Residual.Frame.Fixed
#print axioms PhaseTwo.Residual.Frame.Fixed
#check @PhaseTwo.Residual.Frame.adjust
#print axioms PhaseTwo.Residual.Frame.adjust
#check @PhaseTwo.Residual.Frame.invariant_test
#print axioms PhaseTwo.Residual.Frame.invariant_test
#check @PhaseTwo.Residual.Frame.monomials
#print axioms PhaseTwo.Residual.Frame.monomials
#check @PhaseTwo.Residual.Frame.prescribed
#print axioms PhaseTwo.Residual.Frame.prescribed
#check @PhaseTwo.Residual.Frame.all_values
#print axioms PhaseTwo.Residual.Frame.all_values
#check @PhaseTwo.Residual.Frame.unique
#print axioms PhaseTwo.Residual.Frame.unique
#check @PhaseTwo.Residual.base_lift
#print axioms PhaseTwo.Residual.base_lift
#check @PhaseTwo.Residual.Frame.positive_unit
#print axioms PhaseTwo.Residual.Frame.positive_unit
#check @PhaseTwo.Residual.Frame.adjusted
#print axioms PhaseTwo.Residual.Frame.adjusted
#check @PhaseTwo.Residual.Frame.local_section
#print axioms PhaseTwo.Residual.Frame.local_section
#check @PhaseTwo.Residual.Frame.identity_fixed
#print axioms PhaseTwo.Residual.Frame.identity_fixed
#check @PhaseTwo.Residual.Frame.fibre_one
#print axioms PhaseTwo.Residual.Frame.fibre_one
#check @PhaseTwo.Residual.fibre
#print axioms PhaseTwo.Residual.fibre
#check @PhaseTwo.Residual.square_type
#print axioms PhaseTwo.Residual.square_type
#check @PhaseTwo.Residual.square_finite
#print axioms PhaseTwo.Residual.square_finite
#check @PhaseTwo.Residual.point_bijective
#print axioms PhaseTwo.Residual.point_bijective
#check @PhaseTwo.Residual.map_as_orbit
#print axioms PhaseTwo.Residual.map_as_orbit
#check @PhaseTwo.Residual.square_faithful
#print axioms PhaseTwo.Residual.square_faithful
#check @PhaseTwo.Residual.NoUnipotent
#print axioms PhaseTwo.Residual.NoUnipotent
#check @PhaseTwo.Residual.no_unipotent
#print axioms PhaseTwo.Residual.no_unipotent
#check @PhaseTwo.Residual.reductive
#print axioms PhaseTwo.Residual.reductive
#check @PhaseTwo.Residual.no_unipotent_of_subgroup
#print axioms PhaseTwo.Residual.no_unipotent_of_subgroup
#check @PhaseTwo.Residual.no_unipotent_of_bijective
#print axioms PhaseTwo.Residual.no_unipotent_of_bijective
#check @PhaseTwo.Residual.source_domain
#print axioms PhaseTwo.Residual.source_domain
#check @PhaseTwo.Residual.Factors
#print axioms PhaseTwo.Residual.Factors
#check @PhaseTwo.Residual.fixed
#print axioms PhaseTwo.Residual.fixed
#check @PhaseTwo.Residual.factors_of_norm
#print axioms PhaseTwo.Residual.factors_of_norm
#check @PhaseTwo.Residual.Factors.injective
#print axioms PhaseTwo.Residual.Factors.injective
#check @PhaseTwo.Residual.Factors.opposite
#print axioms PhaseTwo.Residual.Factors.opposite
#check @PhaseTwo.Residual.Factors.restriction
#print axioms PhaseTwo.Residual.Factors.restriction
#check @PhaseTwo.Residual.Factors.squares
#print axioms PhaseTwo.Residual.Factors.squares
#check @PhaseTwo.Residual.Factors.subgroup
#print axioms PhaseTwo.Residual.Factors.subgroup
#check @PhaseTwo.Residual.Factors.map
#print axioms PhaseTwo.Residual.Factors.map
#check @PhaseTwo.Residual.Factors.source
#print axioms PhaseTwo.Residual.Factors.source
#check @PhaseTwo.Residual.Factors.target_finite
#print axioms PhaseTwo.Residual.Factors.target_finite
#check @PhaseTwo.Residual.Factors.bijective
#print axioms PhaseTwo.Residual.Factors.bijective
#check @PhaseTwo.Residual.Factors.target
#print axioms PhaseTwo.Residual.Factors.target
#check @PhaseTwo.Residual.Factors.central_isogeny
#print axioms PhaseTwo.Residual.Factors.central_isogeny
#check @PhaseTwo.Residual.Factors.quotient_surjective
#print axioms PhaseTwo.Residual.Factors.quotient_surjective
#check @PhaseTwo.Rep.orbit_kernel_reduced
#print axioms PhaseTwo.Rep.orbit_kernel_reduced
#check @PhaseTwo.Rep.fixed_parameter_commutes
#print axioms PhaseTwo.Rep.fixed_parameter_commutes
#check @PhaseTwo.Rep.fixed_root_ad_zero
#print axioms PhaseTwo.Rep.fixed_root_ad_zero
#check @PhaseTwo.Residual.Anti
#print axioms PhaseTwo.Residual.Anti
#check @PhaseTwo.Residual.anti_exists
#print axioms PhaseTwo.Residual.anti_exists
#check @PhaseTwo.Residual.swap
#print axioms PhaseTwo.Residual.swap
#check @PhaseTwo.Residual.balanced
#print axioms PhaseTwo.Residual.balanced
#check @PhaseTwo.Residual.Anti.commutator
#print axioms PhaseTwo.Residual.Anti.commutator
#check @PhaseTwo.Residual.restrict_hull
#print axioms PhaseTwo.Residual.restrict_hull
#check @PhaseTwo.Residual.belongs
#print axioms PhaseTwo.Residual.belongs
#check @PhaseTwo.Residual.transverse
#print axioms PhaseTwo.Residual.transverse
#check @PhaseTwo.Residual.inner
#print axioms PhaseTwo.Residual.inner
#check @PhaseTwo.Residual.inner_range
#print axioms PhaseTwo.Residual.inner_range
#check @PhaseTwo.Residual.inner_central
#print axioms PhaseTwo.Residual.inner_central
#check @PhaseTwo.Residual.normalizes_of_balanced
#print axioms PhaseTwo.Residual.normalizes_of_balanced
#check @PhaseTwo.Residual.restricted
#print axioms PhaseTwo.Residual.restricted
#check @PhaseTwo.Residual.split_restriction
#print axioms PhaseTwo.Residual.split_restriction
#check @PhaseTwo.Residual.Anti.realize
#print axioms PhaseTwo.Residual.Anti.realize
#check @PhaseTwo.Residual.dual_origin
#print axioms PhaseTwo.Residual.dual_origin
#check @PhaseTwo.Residual.dual_slope
#print axioms PhaseTwo.Residual.dual_slope
#check @PhaseTwo.Residual.dual_map
#print axioms PhaseTwo.Residual.dual_map
#check @PhaseTwo.Residual.dual_zero
#print axioms PhaseTwo.Residual.dual_zero
#check @PhaseTwo.Residual.dual_unit
#print axioms PhaseTwo.Residual.dual_unit
#check @PhaseTwo.Residual.tangent_kernel
#print axioms PhaseTwo.Residual.tangent_kernel
#check @PhaseTwo.Residual.tangent_surjective
#print axioms PhaseTwo.Residual.tangent_surjective
#check @PhaseTwo.Residual.toral_root
#print axioms PhaseTwo.Residual.toral_root
#check @PhaseTwo.Residual.ad_zero
#print axioms PhaseTwo.Residual.ad_zero
#check @PhaseTwo.Residual.null_lift
#print axioms PhaseTwo.Residual.null_lift
#check @PhaseTwo.Residual.Factors.models
#print axioms PhaseTwo.Residual.Factors.models
#check @PhaseTwo.Residual.Anti.roots
#print axioms PhaseTwo.Residual.Anti.roots
#check @PhaseTwo.Residual.transverse_groups
#print axioms PhaseTwo.Residual.transverse_groups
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
