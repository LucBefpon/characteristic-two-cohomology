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
import PhaseTwo.ParityLeviCell
import PhaseTwo.ParityLeviProjection
import PhaseTwo.ParityLeviMatrix
import PhaseTwo.ParityLeviCompression
import PhaseTwo.ParityLeviFraction
import PhaseTwo.ACArcs
import PhaseTwo.ACPull
import PhaseTwo.ACChart
import PhaseTwo.ACContraction
import PhaseTwo.ACRankOne
import PhaseTwo.ParityCut
import PhaseTwo.ParityDimension
import PhaseTwo.ParityBranch
import PhaseTwo.ParityFinite
import PhaseTwo.ParityPlaces
import PhaseTwo.ParityInfinity
import PhaseTwo.ParityOrigin
import PhaseTwo.ParityModules
import PhaseTwo.ParitySupport
import PhaseTwo.ParityFibers
import PhaseTwo.ParityNormalize
import PhaseTwo.ParityCurve
import PhaseTwo.ParityPath
import PhaseTwo.ParityTest
import PhaseTwo.ParityHomotopy
import PhaseTwo.MinorLaw
import PhaseTwo.MinorRight
import PhaseTwo.MinorLinear
import PhaseTwo.MinorRatio
import PhaseTwo.MinorCell
import PhaseTwo.MinorTranslate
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
import PhaseTwo.DerivedGenerators
import PhaseTwo.DerivedCenter
import PhaseTwo.DerivedReductive
import PhaseTwo.DerivedMinor
import PhaseTwo.DerivedSmith
import PhaseTwo.DerivedTorus
import PhaseTwo.CommIdeal
import PhaseTwo.ABReviewCentral
import PhaseTwo.ABReviewScalar
import PhaseTwo.CommScheme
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
import PhaseTwo.CommExtension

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
#check @PhaseTwo.Parity.Levi.directions
#print axioms PhaseTwo.Parity.Levi.directions
#check @PhaseTwo.Parity.Levi.image_along
#print axioms PhaseTwo.Parity.Levi.image_along
#check @PhaseTwo.Parity.Levi.weight_direction
#print axioms PhaseTwo.Parity.Levi.weight_direction
#check @PhaseTwo.Parity.Levi.dense
#print axioms PhaseTwo.Parity.Levi.dense
#check @PhaseTwo.Parity.Levi.central_weight
#print axioms PhaseTwo.Parity.Levi.central_weight
#check @PhaseTwo.Parity.Levi.central_projection
#print axioms PhaseTwo.Parity.Levi.central_projection
#check @PhaseTwo.Parity.Levi.projections_ext
#print axioms PhaseTwo.Parity.Levi.projections_ext
#check @PhaseTwo.Parity.Levi.high
#print axioms PhaseTwo.Parity.Levi.high
#check @PhaseTwo.Parity.Levi.high_projection
#print axioms PhaseTwo.Parity.Levi.high_projection
#check @PhaseTwo.Parity.Levi.high_high
#print axioms PhaseTwo.Parity.Levi.high_high
#check @PhaseTwo.Parity.Levi.high_central
#print axioms PhaseTwo.Parity.Levi.high_central
#check @PhaseTwo.Parity.Levi.high_weight
#print axioms PhaseTwo.Parity.Levi.high_weight
#check @PhaseTwo.Parity.Levi.high_raising
#print axioms PhaseTwo.Parity.Levi.high_raising
#check @PhaseTwo.Parity.Levi.high_lowering
#print axioms PhaseTwo.Parity.Levi.high_lowering
#check @PhaseTwo.Parity.Levi.cramer_value
#print axioms PhaseTwo.Parity.Levi.cramer_value
#check @PhaseTwo.Parity.Levi.regular_inverse
#print axioms PhaseTwo.Parity.Levi.regular_inverse
#check @PhaseTwo.Parity.Levi.compression
#print axioms PhaseTwo.Parity.Levi.compression
#check @PhaseTwo.Parity.Levi.compression_apply
#print axioms PhaseTwo.Parity.Levi.compression_apply
#check @PhaseTwo.Parity.Levi.compression_regular
#print axioms PhaseTwo.Parity.Levi.compression_regular
#check @PhaseTwo.Parity.Levi.compression_central
#print axioms PhaseTwo.Parity.Levi.compression_central
#check @PhaseTwo.Parity.Levi.compression_inverse
#print axioms PhaseTwo.Parity.Levi.compression_inverse
#check @PhaseTwo.Parity.Levi.compression_det
#print axioms PhaseTwo.Parity.Levi.compression_det
#check @PhaseTwo.Parity.Levi.compression_solve
#print axioms PhaseTwo.Parity.Levi.compression_solve
#check @PhaseTwo.Parity.Levi.weight_fraction
#print axioms PhaseTwo.Parity.Levi.weight_fraction
#check @PhaseTwo.Parity.Levi.Fraction
#print axioms PhaseTwo.Parity.Levi.Fraction
#check @PhaseTwo.Parity.Levi.fraction_sum
#print axioms PhaseTwo.Parity.Levi.fraction_sum
#check @PhaseTwo.Parity.Levi.regular_fraction
#print axioms PhaseTwo.Parity.Levi.regular_fraction
#check @PhaseTwo.Parity.Levi.inverse_on_points
#print axioms PhaseTwo.Parity.Levi.inverse_on_points
#check @PhaseTwo.Parity.Levi.normalized_fraction
#print axioms PhaseTwo.Parity.Levi.normalized_fraction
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
#check @PhaseTwo.Parity.cut_chain
#print axioms PhaseTwo.Parity.cut_chain
#check @PhaseTwo.Parity.cut_list
#print axioms PhaseTwo.Parity.cut_list
#check @PhaseTwo.Parity.polynomial_cut
#print axioms PhaseTwo.Parity.polynomial_cut
#check @PhaseTwo.Parity.principal_height
#print axioms PhaseTwo.Parity.principal_height
#check @PhaseTwo.Parity.component_dimension
#print axioms PhaseTwo.Parity.component_dimension
#check @PhaseTwo.Parity.dimension_maximal
#print axioms PhaseTwo.Parity.dimension_maximal
#check @PhaseTwo.Parity.component_maximal
#print axioms PhaseTwo.Parity.component_maximal
#check @PhaseTwo.Parity.affine_maximal
#print axioms PhaseTwo.Parity.affine_maximal
#check @PhaseTwo.Parity.threefold
#print axioms PhaseTwo.Parity.threefold
#check @PhaseTwo.Parity.Curve
#print axioms PhaseTwo.Parity.Curve
#check @PhaseTwo.Parity.Incidence
#print axioms PhaseTwo.Parity.Incidence
#check @PhaseTwo.Parity.threefold_map
#print axioms PhaseTwo.Parity.threefold_map
#check @PhaseTwo.Parity.Incidence.vanish
#print axioms PhaseTwo.Parity.Incidence.vanish
#check @PhaseTwo.Parity.Source
#print axioms PhaseTwo.Parity.Source
#check @PhaseTwo.Parity.eqn
#print axioms PhaseTwo.Parity.eqn
#check @PhaseTwo.Parity.family
#print axioms PhaseTwo.Parity.family
#check @PhaseTwo.Parity.base
#print axioms PhaseTwo.Parity.base
#check @PhaseTwo.Parity.Challenge
#print axioms PhaseTwo.Parity.Challenge
#check @PhaseTwo.Parity.equation_origin
#print axioms PhaseTwo.Parity.equation_origin
#check @PhaseTwo.Parity.Challenge.prime
#print axioms PhaseTwo.Parity.Challenge.prime
#check @PhaseTwo.Parity.quotient_generate
#print axioms PhaseTwo.Parity.quotient_generate
#check @PhaseTwo.Parity.quotient_divisible
#print axioms PhaseTwo.Parity.quotient_divisible
#check @PhaseTwo.Parity.Challenge.curve
#print axioms PhaseTwo.Parity.Challenge.curve
#check @PhaseTwo.Parity.Curve.ker_origin
#print axioms PhaseTwo.Parity.Curve.ker_origin
#check @PhaseTwo.Parity.Curve.origin_maximal
#print axioms PhaseTwo.Parity.Curve.origin_maximal
#check @PhaseTwo.Parity.Curve.parameter_injective
#print axioms PhaseTwo.Parity.Curve.parameter_injective
#check @PhaseTwo.Parity.Curve.generic_injection
#print axioms PhaseTwo.Parity.Curve.generic_injection
#check @PhaseTwo.Parity.Curve.finite_field
#print axioms PhaseTwo.Parity.Curve.finite_field
#check @PhaseTwo.Parity.Place
#print axioms PhaseTwo.Parity.Place
#check @PhaseTwo.Parity.clear_place
#print axioms PhaseTwo.Parity.clear_place
#check @PhaseTwo.Parity.place_unit
#print axioms PhaseTwo.Parity.place_unit
#check @PhaseTwo.Parity.maximal_principal
#print axioms PhaseTwo.Parity.maximal_principal
#check @PhaseTwo.Parity.place_integrally_closed
#print axioms PhaseTwo.Parity.place_integrally_closed
#check @PhaseTwo.Parity.nonunit_iff_vanish
#print axioms PhaseTwo.Parity.nonunit_iff_vanish
#check @PhaseTwo.Parity.residue
#print axioms PhaseTwo.Parity.residue
#check @PhaseTwo.Parity.residue_map
#print axioms PhaseTwo.Parity.residue_map
#check @PhaseTwo.Parity.residue_surjective
#print axioms PhaseTwo.Parity.residue_surjective
#check @PhaseTwo.Parity.residue_vanish
#print axioms PhaseTwo.Parity.residue_vanish
#check @PhaseTwo.Parity.inverse_of_pole
#print axioms PhaseTwo.Parity.inverse_of_pole
#check @PhaseTwo.Parity.scale_coordinates
#print axioms PhaseTwo.Parity.scale_coordinates
#check @PhaseTwo.Parity.projective_coordinates
#print axioms PhaseTwo.Parity.projective_coordinates
#check @PhaseTwo.Parity.scaled_equation
#print axioms PhaseTwo.Parity.scaled_equation
#check @PhaseTwo.Parity.residue_even_of_pole
#print axioms PhaseTwo.Parity.residue_even_of_pole
#check @PhaseTwo.Parity.Curve.local_coordinates
#print axioms PhaseTwo.Parity.Curve.local_coordinates
#check @PhaseTwo.Parity.Curve.origin_prime
#print axioms PhaseTwo.Parity.Curve.origin_prime
#check @PhaseTwo.Parity.Curve.atOrigin
#print axioms PhaseTwo.Parity.Curve.atOrigin
#check @PhaseTwo.Parity.Curve.localEval
#print axioms PhaseTwo.Parity.Curve.localEval
#check @PhaseTwo.Parity.Curve.localEval_map
#print axioms PhaseTwo.Parity.Curve.localEval_map
#check @PhaseTwo.Parity.Curve.localEval_divides
#print axioms PhaseTwo.Parity.Curve.localEval_divides
#check @PhaseTwo.Parity.Curve.integer_atOrigin
#print axioms PhaseTwo.Parity.Curve.integer_atOrigin
#check @PhaseTwo.Parity.Curve.dominates
#print axioms PhaseTwo.Parity.Curve.dominates
#check @PhaseTwo.Parity.Curve.evaluation
#print axioms PhaseTwo.Parity.Curve.evaluation
#check @PhaseTwo.Parity.EvenSupport
#print axioms PhaseTwo.Parity.EvenSupport
#check @PhaseTwo.Parity.even_dimension
#print axioms PhaseTwo.Parity.even_dimension
#check @PhaseTwo.Parity.EvenSupport.even
#print axioms PhaseTwo.Parity.EvenSupport.even
#check @PhaseTwo.Parity.fiber_annihilated
#print axioms PhaseTwo.Parity.fiber_annihilated
#check @PhaseTwo.Parity.odd_of_evaluation
#print axioms PhaseTwo.Parity.odd_of_evaluation
#check @PhaseTwo.Parity.Curve.pole_above_one
#print axioms PhaseTwo.Parity.Curve.pole_above_one
#check @PhaseTwo.Parity.Curve.even_one
#print axioms PhaseTwo.Parity.Curve.even_one
#check @PhaseTwo.Parity.Curve.odd_zero
#print axioms PhaseTwo.Parity.Curve.odd_zero
#check @PhaseTwo.Parity.over
#print axioms PhaseTwo.Parity.over
#check @PhaseTwo.Parity.Fiber
#print axioms PhaseTwo.Parity.Fiber
#check @PhaseTwo.Parity.specialize
#print axioms PhaseTwo.Parity.specialize
#check @PhaseTwo.Parity.specialize_apply
#print axioms PhaseTwo.Parity.specialize_apply
#check @PhaseTwo.Parity.specialize_ker
#print axioms PhaseTwo.Parity.specialize_ker
#check @PhaseTwo.Parity.specialize_surjective
#print axioms PhaseTwo.Parity.specialize_surjective
#check @PhaseTwo.Parity.fiberEquiv
#print axioms PhaseTwo.Parity.fiberEquiv
#check @PhaseTwo.Parity.fiber_dimensions
#print axioms PhaseTwo.Parity.fiber_dimensions
#check @PhaseTwo.Parity.FinitePowers
#print axioms PhaseTwo.Parity.FinitePowers
#check @PhaseTwo.Parity.polynomial_fractions
#print axioms PhaseTwo.Parity.polynomial_fractions
#check @PhaseTwo.Parity.finite_polynomial_powers
#print axioms PhaseTwo.Parity.finite_polynomial_powers
#check @PhaseTwo.Parity.finite_integral_closure
#print axioms PhaseTwo.Parity.finite_integral_closure
#check @PhaseTwo.Parity.dedekind_closure
#print axioms PhaseTwo.Parity.dedekind_closure
#check @PhaseTwo.Parity.Curve.contradiction
#print axioms PhaseTwo.Parity.Curve.contradiction
#check @PhaseTwo.Parity.Curve.impossible
#print axioms PhaseTwo.Parity.Curve.impossible
#check @PhaseTwo.Parity.no_challenge
#print axioms PhaseTwo.Parity.no_challenge
#check @PhaseTwo.Parity.Three
#print axioms PhaseTwo.Parity.Three
#check @PhaseTwo.Parity.universal
#print axioms PhaseTwo.Parity.universal
#check @PhaseTwo.Parity.threefold_polynomial
#print axioms PhaseTwo.Parity.threefold_polynomial
#check @PhaseTwo.Parity.universal_relation
#print axioms PhaseTwo.Parity.universal_relation
#check @PhaseTwo.Parity.quad
#print axioms PhaseTwo.Parity.quad
#check @PhaseTwo.Parity.quad_map
#print axioms PhaseTwo.Parity.quad_map
#check @PhaseTwo.Parity.incidence_chart
#print axioms PhaseTwo.Parity.incidence_chart
#check @PhaseTwo.Parity.transport_zero
#print axioms PhaseTwo.Parity.transport_zero
#check @PhaseTwo.Parity.transport_one
#print axioms PhaseTwo.Parity.transport_one
#check @PhaseTwo.Parity.exists_challenge
#print axioms PhaseTwo.Parity.exists_challenge
#check @PhaseTwo.Parity.no_path
#print axioms PhaseTwo.Parity.no_path
#check @PhaseTwo.Parity.values
#print axioms PhaseTwo.Parity.values
#check @PhaseTwo.Parity.values_tmul
#print axioms PhaseTwo.Parity.values_tmul
#check @PhaseTwo.Parity.Test
#print axioms PhaseTwo.Parity.Test
#check @PhaseTwo.Parity.Imperfect
#print axioms PhaseTwo.Parity.Imperfect
#check @PhaseTwo.Parity.parameter
#print axioms PhaseTwo.Parity.parameter
#check @PhaseTwo.Parity.RationalTest
#print axioms PhaseTwo.Parity.RationalTest
#check @PhaseTwo.Parity.three_reduced
#print axioms PhaseTwo.Parity.three_reduced
#check @PhaseTwo.Parity.evaluate
#print axioms PhaseTwo.Parity.evaluate
#check @PhaseTwo.Parity.poly_eval_map
#print axioms PhaseTwo.Parity.poly_eval_map
#check @PhaseTwo.Parity.contract_paths
#print axioms PhaseTwo.Parity.contract_paths
#check @PhaseTwo.Parity.join_involutions
#print axioms PhaseTwo.Parity.join_involutions
#check @PhaseTwo.Parity.values_extend
#print axioms PhaseTwo.Parity.values_extend
#check @PhaseTwo.Parity.values_evaluate
#print axioms PhaseTwo.Parity.values_evaluate
#check @PhaseTwo.Parity.one_vertex
#print axioms PhaseTwo.Parity.one_vertex
#check @PhaseTwo.Minor.Law
#print axioms PhaseTwo.Minor.Law
#check @PhaseTwo.Minor.RightFraction
#print axioms PhaseTwo.Minor.RightFraction
#check @PhaseTwo.Minor.right_sum
#print axioms PhaseTwo.Minor.right_sum
#check @PhaseTwo.Minor.right_weight
#print axioms PhaseTwo.Minor.right_weight
#check @PhaseTwo.Minor.right_regular
#print axioms PhaseTwo.Minor.right_regular
#check @PhaseTwo.Minor.diagonal_detect
#print axioms PhaseTwo.Minor.diagonal_detect
#check @PhaseTwo.Minor.parameter_weight
#print axioms PhaseTwo.Minor.parameter_weight
#check @PhaseTwo.Minor.lower_coordinate
#print axioms PhaseTwo.Minor.lower_coordinate
#check @PhaseTwo.Minor.Ratio
#print axioms PhaseTwo.Minor.Ratio
#check @PhaseTwo.Minor.Ratio.refl
#print axioms PhaseTwo.Minor.Ratio.refl
#check @PhaseTwo.Minor.Ratio.trans
#print axioms PhaseTwo.Minor.Ratio.trans
#check @PhaseTwo.Minor.Ratio.symm
#print axioms PhaseTwo.Minor.Ratio.symm
#check @PhaseTwo.Minor.right_ne
#print axioms PhaseTwo.Minor.right_ne
#check @PhaseTwo.Minor.Ratio.shift
#print axioms PhaseTwo.Minor.Ratio.shift
#check @PhaseTwo.Minor.preserving
#print axioms PhaseTwo.Minor.preserving
#check @PhaseTwo.Minor.Ratio.clear
#print axioms PhaseTwo.Minor.Ratio.clear
#check @PhaseTwo.Minor.contract_mul
#print axioms PhaseTwo.Minor.contract_mul
#check @PhaseTwo.Minor.simple_formula
#print axioms PhaseTwo.Minor.simple_formula
#check @PhaseTwo.Minor.root_ratio
#print axioms PhaseTwo.Minor.root_ratio
#check @PhaseTwo.Minor.translate_span
#print axioms PhaseTwo.Minor.translate_span
#check @PhaseTwo.Minor.translate_ratio
#print axioms PhaseTwo.Minor.translate_ratio
#check @PhaseTwo.Minor.translate_power
#print axioms PhaseTwo.Minor.translate_power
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
#check @PhaseTwo.Derived.generators
#print axioms PhaseTwo.Derived.generators
#check @PhaseTwo.Derived.simpleGroup
#print axioms PhaseTwo.Derived.simpleGroup
#check @PhaseTwo.Derived.parameter_mem
#print axioms PhaseTwo.Derived.parameter_mem
#check @PhaseTwo.Derived.root_mem
#print axioms PhaseTwo.Derived.root_mem
#check @PhaseTwo.Derived.torus_normalizes
#print axioms PhaseTwo.Derived.torus_normalizes
#check @PhaseTwo.Derived.simple_mem
#print axioms PhaseTwo.Derived.simple_mem
#check @PhaseTwo.Derived.simple_normal
#print axioms PhaseTwo.Derived.simple_normal
#check @PhaseTwo.Derived.torus_generate
#print axioms PhaseTwo.Derived.torus_generate
#check @PhaseTwo.Derived.simple_eq
#print axioms PhaseTwo.Derived.simple_eq
#check @PhaseTwo.Derived.average
#print axioms PhaseTwo.Derived.average
#check @PhaseTwo.Derived.average_central
#print axioms PhaseTwo.Derived.average_central
#check @PhaseTwo.Derived.torus_center
#print axioms PhaseTwo.Derived.torus_center
#check @PhaseTwo.Derived.center_generate
#print axioms PhaseTwo.Derived.center_generate
#check @PhaseTwo.Derived.derived_center
#print axioms PhaseTwo.Derived.derived_center
#check @PhaseTwo.Derived.derived_connected
#print axioms PhaseTwo.Derived.derived_connected
#check @PhaseTwo.Derived.normal_in_G
#print axioms PhaseTwo.Derived.normal_in_G
#check @PhaseTwo.Derived.derived_reductive
#print axioms PhaseTwo.Derived.derived_reductive
#check @PhaseTwo.Derived.weight_free
#print axioms PhaseTwo.Derived.weight_free
#check @PhaseTwo.Derived.root_fixes
#print axioms PhaseTwo.Derived.root_fixes
#check @PhaseTwo.Derived.derived_fixes
#print axioms PhaseTwo.Derived.derived_fixes
#check @PhaseTwo.Derived.free_minor
#print axioms PhaseTwo.Derived.free_minor
#check @PhaseTwo.Derived.derived_minor
#print axioms PhaseTwo.Derived.derived_minor
#check @PhaseTwo.Derived.torus_kernel
#print axioms PhaseTwo.Derived.torus_kernel
#check @PhaseTwo.Derived.divisible
#print axioms PhaseTwo.Derived.divisible
#check @PhaseTwo.Derived.extend_character
#print axioms PhaseTwo.Derived.extend_character
#check @PhaseTwo.Derived.monomial_eval
#print axioms PhaseTwo.Derived.monomial_eval
#check @PhaseTwo.Derived.monomial_repr
#print axioms PhaseTwo.Derived.monomial_repr
#check @PhaseTwo.Derived.solve_torus
#print axioms PhaseTwo.Derived.solve_torus
#check @PhaseTwo.Derived.coroot_word
#print axioms PhaseTwo.Derived.coroot_word
#check @PhaseTwo.Derived.coroot_mem
#print axioms PhaseTwo.Derived.coroot_mem
#check @PhaseTwo.Derived.sc_mem
#print axioms PhaseTwo.Derived.sc_mem
#check @PhaseTwo.Derived.derived_torus
#print axioms PhaseTwo.Derived.derived_torus
#check @PhaseTwo.Derived.derived_range
#print axioms PhaseTwo.Derived.derived_range
#check @PhaseTwo.Derived.derived_closed
#print axioms PhaseTwo.Derived.derived_closed
#check @PhaseTwo.Commutator.sends
#print axioms PhaseTwo.Commutator.sends
#check @PhaseTwo.Commutator.ideal
#print axioms PhaseTwo.Commutator.ideal
#check @PhaseTwo.Commutator.mem
#print axioms PhaseTwo.Commutator.mem
#check @PhaseTwo.Commutator.hull_range
#print axioms PhaseTwo.Commutator.hull_range
#check @PhaseTwo.Commutator.ideal_hull
#print axioms PhaseTwo.Commutator.ideal_hull
#check @PhaseTwo.Commutator.extendPoint
#print axioms PhaseTwo.Commutator.extendPoint
#check @PhaseTwo.Commutator.extend_eval
#print axioms PhaseTwo.Commutator.extend_eval
#check @PhaseTwo.Commutator.ideal_extend
#print axioms PhaseTwo.Commutator.ideal_extend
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
#check @PhaseTwo.Commutator.pointHom
#print axioms PhaseTwo.Commutator.pointHom
#check @PhaseTwo.Commutator.extend_test
#print axioms PhaseTwo.Commutator.extend_test
#check @PhaseTwo.Commutator.test_at
#print axioms PhaseTwo.Commutator.test_at
#check @PhaseTwo.Commutator.equations
#print axioms PhaseTwo.Commutator.equations
#check @PhaseTwo.Commutator.group
#print axioms PhaseTwo.Commutator.group
#check @PhaseTwo.Commutator.incl
#print axioms PhaseTwo.Commutator.incl
#check @PhaseTwo.Commutator.closed
#print axioms PhaseTwo.Commutator.closed
#check @PhaseTwo.Commutator.finite
#print axioms PhaseTwo.Commutator.finite
#check @PhaseTwo.Commutator.points
#print axioms PhaseTwo.Commutator.points
#check @PhaseTwo.Commutator.contains
#print axioms PhaseTwo.Commutator.contains
#check @PhaseTwo.Commutator.smallest
#print axioms PhaseTwo.Commutator.smallest
#check @PhaseTwo.Commutator.universal
#print axioms PhaseTwo.Commutator.universal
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
#check @PhaseTwo.Commutator.iso_points
#print axioms PhaseTwo.Commutator.iso_points
#check @PhaseTwo.Commutator.reductive_iso
#print axioms PhaseTwo.Commutator.reductive_iso
#check @PhaseTwo.Commutator.scalar_range
#print axioms PhaseTwo.Commutator.scalar_range
#check @PhaseTwo.Commutator.base_change
#print axioms PhaseTwo.Commutator.base_change
#check @PhaseTwo.Commutator.geometric
#print axioms PhaseTwo.Commutator.geometric
#check @PhaseTwo.Commutator.reductive
#print axioms PhaseTwo.Commutator.reductive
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
