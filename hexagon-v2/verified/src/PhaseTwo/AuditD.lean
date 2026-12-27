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
import PhaseTwo.MinorPID
import PhaseTwo.Minor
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
import PhaseTwo.ACSmall
import PhaseTwo.ACSubdiagramStar
import PhaseTwo.ACSubdiagramTriangle
import PhaseTwo.ACSubdiagramSelect
import PhaseTwo.ACSubdiagramSlice
import PhaseTwo.RepOrder
import PhaseTwo.RepRoots
import PhaseTwo.RepPosition
import PhaseTwo.ACSubdiagramPosition
import PhaseTwo.ACSubdiagramTransfer
import PhaseTwo.ACSubdiagramNodes
import PhaseTwo.ACSubdiagram
import PhaseTwo.LoopWeight
import PhaseTwo.LoopLattice
import PhaseTwo.LoopCurve
import PhaseTwo.LoopPower
import PhaseTwo.LoopPath
import PhaseTwo.LoopSaturated
import PhaseTwo.LoopCentral
import PhaseTwo.LoopChamber
import PhaseTwo.Parity
import PhaseTwo.ParityLeviTensor
import PhaseTwo.ParityLeviRestriction
import PhaseTwo.ParityLevi
import PhaseTwo.Loop
import PhaseTwo.GroundJets
import PhaseTwo.GroundGrade
import PhaseTwo.GroundRigid
import PhaseTwo.GroundStep
import PhaseTwo.GroundScalar
import PhaseTwo.GroundDefect
import PhaseTwo.GroundDescent
import PhaseTwo.GroundHomotopy
import PhaseTwo.Ground
import PhaseTwo.DefectGoodModel
import PhaseTwo.DefectGoodNormalization
import PhaseTwo.DefectGoodProjection
import PhaseTwo.DefectGoodOperators
import PhaseTwo.DefectGoodTorus
import PhaseTwo.DefectGoodRoots
import PhaseTwo.DefectGoodFixed
import PhaseTwo.DefectGoodSquare
import PhaseTwo.DefectGoodSummand
import PhaseTwo.DefectGoodRetraction
import PhaseTwo.DefectGoodTransport
import PhaseTwo.DefectGoodPair
import PhaseTwo.DefectGood
import PhaseTwo.RepLifts
import PhaseTwo.RepGroup
import PhaseTwo.RepLie
import PhaseTwo.RepArc
import PhaseTwo.RepUniqueness
import PhaseTwo.RepIntegration
import PhaseTwo.DKernel
import PhaseTwo.DRelative
import PhaseTwo.ACExtreme
import PhaseTwo.ACLine
import PhaseTwo.ACString
import PhaseTwo.ACReciprocal
import PhaseTwo.ACInduction
import PhaseTwo.ACOuter
import PhaseTwo.ACCorner
import PhaseTwo.ACWord
import PhaseTwo.ACSystem
import PhaseTwo.ACLift
import PhaseTwo.ACQuartic
import PhaseTwo.ACFoldedWord
import PhaseTwo.ACFoldedWeyl
import PhaseTwo.ACFoldedAction
import PhaseTwo.ACWordPower
import PhaseTwo.ACFoldedDescent
import PhaseTwo.ACFoldedTest
import PhaseTwo.ACFolded
import PhaseTwo.ACShear
import PhaseTwo.ACFieldColumn
import PhaseTwo.ACGenerators
import PhaseTwo.ACAdDetect
import PhaseTwo.ACVisible
import PhaseTwo.ACProfiles
import PhaseTwo.ACSpinTable
import PhaseTwo.ACPieces
import PhaseTwo.ACPieceRules
import PhaseTwo.ACFoldColumns
import PhaseTwo.ACSpinOrbit
import PhaseTwo.ACHexagon
import PhaseTwo.ACMiddle
import PhaseTwo.ACHexTable
import PhaseTwo.ACNoJet
import PhaseTwo.ACSix
import PhaseTwo.ACHexColumn
import PhaseTwo.ACSpinDataRows
import PhaseTwo.ACSpinDataWeights
import PhaseTwo.ACSpinDataSeparate
import PhaseTwo.ACSpinData
import PhaseTwo.ACSmallTest
import PhaseTwo.D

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
#check @PhaseTwo.Minor.span_divides
#print axioms PhaseTwo.Minor.span_divides
#check @PhaseTwo.Minor.primitive_unit
#print axioms PhaseTwo.Minor.primitive_unit
#check @PhaseTwo.Minor.common_power
#print axioms PhaseTwo.Minor.common_power
#check @PhaseTwo.Minor.endpoint_power
#print axioms PhaseTwo.Minor.endpoint_power
#check @PhaseTwo.Minor.homotopy_law
#print axioms PhaseTwo.Minor.homotopy_law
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
#check @CharTwo.PhaseTwo.AC.SmallDiagram
#print axioms CharTwo.PhaseTwo.AC.SmallDiagram
#check @CharTwo.PhaseTwo.AC.no_subsolution
#print axioms CharTwo.PhaseTwo.AC.no_subsolution
#check @CharTwo.PhaseTwo.AC.star_bound
#print axioms CharTwo.PhaseTwo.AC.star_bound
#check @CharTwo.PhaseTwo.AC.star_compare
#print axioms CharTwo.PhaseTwo.AC.star_compare
#check @CharTwo.PhaseTwo.AC.row_three
#print axioms CharTwo.PhaseTwo.AC.row_three
#check @CharTwo.PhaseTwo.AC.edge_distinct
#print axioms CharTwo.PhaseTwo.AC.edge_distinct
#check @CharTwo.PhaseTwo.AC.two_neighbors
#print axioms CharTwo.PhaseTwo.AC.two_neighbors
#check @CharTwo.PhaseTwo.AC.neighbors_orthogonal
#print axioms CharTwo.PhaseTwo.AC.neighbors_orthogonal
#check @CharTwo.PhaseTwo.AC.Patch
#print axioms CharTwo.PhaseTwo.AC.Patch
#check @CharTwo.PhaseTwo.AC.pick_neighbor
#print axioms CharTwo.PhaseTwo.AC.pick_neighbor
#check @CharTwo.PhaseTwo.AC.select_patch
#print axioms CharTwo.PhaseTwo.AC.select_patch
#check @CharTwo.PhaseTwo.AC.metric_dual
#print axioms CharTwo.PhaseTwo.AC.metric_dual
#check @CharTwo.PhaseTwo.AC.select_cocharacter
#print axioms CharTwo.PhaseTwo.AC.select_cocharacter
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
#check @CharTwo.PhaseTwo.AC.LeviFace
#print axioms CharTwo.PhaseTwo.AC.LeviFace
#check @CharTwo.PhaseTwo.AC.levi_face
#print axioms CharTwo.PhaseTwo.AC.levi_face
#check @CharTwo.PhaseTwo.AC.LeviFace.pair
#print axioms CharTwo.PhaseTwo.AC.LeviFace.pair
#check @CharTwo.PhaseTwo.AC.Patch.transfer
#print axioms CharTwo.PhaseTwo.AC.Patch.transfer
#check @CharTwo.PhaseTwo.AC.LeviFace.simple
#print axioms CharTwo.PhaseTwo.AC.LeviFace.simple
#check @CharTwo.PhaseTwo.AC.LeviFace.node
#print axioms CharTwo.PhaseTwo.AC.LeviFace.node
#check @CharTwo.PhaseTwo.AC.LeviFace.node_injective
#print axioms CharTwo.PhaseTwo.AC.LeviFace.node_injective
#check @CharTwo.PhaseTwo.AC.LeviFace.node_range
#print axioms CharTwo.PhaseTwo.AC.LeviFace.node_range
#check @CharTwo.PhaseTwo.AC.LeviFace.off
#print axioms CharTwo.PhaseTwo.AC.LeviFace.off
#check @CharTwo.PhaseTwo.AC.LeviFace.saturated
#print axioms CharTwo.PhaseTwo.AC.LeviFace.saturated
#check @CharTwo.PhaseTwo.AC.exists_small_levi
#print axioms CharTwo.PhaseTwo.AC.exists_small_levi
#check @PhaseTwo.Loop.matrix
#print axioms PhaseTwo.Loop.matrix
#check @PhaseTwo.Loop.nonsingular
#print axioms PhaseTwo.Loop.nonsingular
#check @PhaseTwo.Loop.fundamental
#print axioms PhaseTwo.Loop.fundamental
#check @PhaseTwo.Loop.anti_half
#print axioms PhaseTwo.Loop.anti_half
#check @PhaseTwo.Loop.detect
#print axioms PhaseTwo.Loop.detect
#check @PhaseTwo.Loop.witness
#print axioms PhaseTwo.Loop.witness
#check @PhaseTwo.Loop.line
#print axioms PhaseTwo.Loop.line
#check @PhaseTwo.Loop.line_at
#print axioms PhaseTwo.Loop.line_at
#check @PhaseTwo.Loop.laurent_points
#print axioms PhaseTwo.Loop.laurent_points
#check @PhaseTwo.Loop.line_conjugate
#print axioms PhaseTwo.Loop.line_conjugate
#check @PhaseTwo.Loop.line_involution
#print axioms PhaseTwo.Loop.line_involution
#check @PhaseTwo.Loop.line_minor
#print axioms PhaseTwo.Loop.line_minor
#check @PhaseTwo.Loop.Rational
#print axioms PhaseTwo.Loop.Rational
#check @PhaseTwo.Loop.variableUnit
#print axioms PhaseTwo.Loop.variableUnit
#check @PhaseTwo.Loop.variable_not_power
#print axioms PhaseTwo.Loop.variable_not_power
#check @PhaseTwo.Loop.Joined
#print axioms PhaseTwo.Loop.Joined
#check @PhaseTwo.Loop.joined_of_contraction
#print axioms PhaseTwo.Loop.joined_of_contraction
#check @PhaseTwo.Loop.Joined.translate
#print axioms PhaseTwo.Loop.Joined.translate
#check @PhaseTwo.Loop.genericLine
#print axioms PhaseTwo.Loop.genericLine
#check @PhaseTwo.Loop.Joined.line_path
#print axioms PhaseTwo.Loop.Joined.line_path
#check @PhaseTwo.Loop.generic_minor
#print axioms PhaseTwo.Loop.generic_minor
#check @PhaseTwo.Loop.Joined.saturated
#print axioms PhaseTwo.Loop.Joined.saturated
#check @PhaseTwo.Loop.saturated_of_face_contraction
#print axioms PhaseTwo.Loop.saturated_of_face_contraction
#check @PhaseTwo.Loop.full_face
#print axioms PhaseTwo.Loop.full_face
#check @PhaseTwo.Loop.saturated_of_contraction
#print axioms PhaseTwo.Loop.saturated_of_contraction
#check @PhaseTwo.Loop.tangent_weight
#print axioms PhaseTwo.Loop.tangent_weight
#check @PhaseTwo.Loop.defining_subtorus
#print axioms PhaseTwo.Loop.defining_subtorus
#check @PhaseTwo.Loop.tangent_image
#print axioms PhaseTwo.Loop.tangent_image
#check @PhaseTwo.Loop.signed_face
#print axioms PhaseTwo.Loop.signed_face
#check @PhaseTwo.Loop.perturb
#print axioms PhaseTwo.Loop.perturb
#check @PhaseTwo.Loop.standard_line
#print axioms PhaseTwo.Loop.standard_line
#check @PhaseTwo.Loop.standard_face
#print axioms PhaseTwo.Loop.standard_face
#check @PhaseTwo.Parity.Test.blocks_contraction
#print axioms PhaseTwo.Parity.Test.blocks_contraction
#check @PhaseTwo.Parity.Test.not_contractible
#print axioms PhaseTwo.Parity.Test.not_contractible
#check @PhaseTwo.Parity.rational_blocks_contraction
#print axioms PhaseTwo.Parity.rational_blocks_contraction
#check @PhaseTwo.Parity.rational_not_contractible
#print axioms PhaseTwo.Parity.rational_not_contractible
#check @PhaseTwo.Parity.not_stably_isomorphic
#print axioms PhaseTwo.Parity.not_stably_isomorphic
#check @PhaseTwo.Parity.not_isomorphic
#print axioms PhaseTwo.Parity.not_isomorphic
#check @PhaseTwo.Parity.Levi.Extends
#print axioms PhaseTwo.Parity.Levi.Extends
#check @PhaseTwo.Parity.Levi.specialize_scalar
#print axioms PhaseTwo.Parity.Levi.specialize_scalar
#check @PhaseTwo.Parity.Levi.extend_tensor
#print axioms PhaseTwo.Parity.Levi.extend_tensor
#check @PhaseTwo.Parity.Levi.extend_family
#print axioms PhaseTwo.Parity.Levi.extend_family
#check @PhaseTwo.Parity.Levi.dense_tensor
#print axioms PhaseTwo.Parity.Levi.dense_tensor
#check @PhaseTwo.Parity.Levi.pull
#print axioms PhaseTwo.Parity.Levi.pull
#check @PhaseTwo.Parity.Levi.pull_specialize
#print axioms PhaseTwo.Parity.Levi.pull_specialize
#check @PhaseTwo.Parity.Levi.pull_values
#print axioms PhaseTwo.Parity.Levi.pull_values
#check @PhaseTwo.Parity.Levi.quad_scale
#print axioms PhaseTwo.Parity.Levi.quad_scale
#check @PhaseTwo.Parity.Levi.specialize_quad
#print axioms PhaseTwo.Parity.Levi.specialize_quad
#check @PhaseTwo.Parity.Levi.Extends.restrict
#print axioms PhaseTwo.Parity.Levi.Extends.restrict
#check @PhaseTwo.Parity.Levi.Extends.at_point
#print axioms PhaseTwo.Parity.Levi.Extends.at_point
#check @PhaseTwo.Parity.Levi.extend_quad
#print axioms PhaseTwo.Parity.Levi.extend_quad
#check @PhaseTwo.Parity.Test.extend_levis
#print axioms PhaseTwo.Parity.Test.extend_levis
#check @PhaseTwo.Parity.rational_test_of_levi
#print axioms PhaseTwo.Parity.rational_test_of_levi
#check @PhaseTwo.Parity.not_stably_isomorphic_of_levi
#print axioms PhaseTwo.Parity.not_stably_isomorphic_of_levi
#check @PhaseTwo.Parity.not_isomorphic_of_levi
#print axioms PhaseTwo.Parity.not_isomorphic_of_levi
#check @PhaseTwo.Loop.saturated_of_levi_contraction
#print axioms PhaseTwo.Loop.saturated_of_levi_contraction
#check @PhaseTwo.Loop.no_test_of_levi_contraction
#print axioms PhaseTwo.Loop.no_test_of_levi_contraction
#check @PhaseTwo.Loop.saturated_of_stable_iso
#print axioms PhaseTwo.Loop.saturated_of_stable_iso
#check @PhaseTwo.Loop.saturated_of_iso
#print axioms PhaseTwo.Loop.saturated_of_iso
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
#check @PhaseTwo.DefectGood.Retract
#print axioms PhaseTwo.DefectGood.Retract
#check @PhaseTwo.DefectGood.monomial_mem
#print axioms PhaseTwo.DefectGood.monomial_mem
#check @PhaseTwo.DefectGood.monomial_mem_of_component
#print axioms PhaseTwo.DefectGood.monomial_mem_of_component
#check @PhaseTwo.DefectGood.Retract.stable_range
#print axioms PhaseTwo.DefectGood.Retract.stable_range
#check @PhaseTwo.DefectGood.Retract.stable_ker
#print axioms PhaseTwo.DefectGood.Retract.stable_ker
#check @PhaseTwo.DefectGood.Retract.incl_level
#print axioms PhaseTwo.DefectGood.Retract.incl_level
#check @PhaseTwo.DefectGood.Retract.proj_level
#print axioms PhaseTwo.DefectGood.Retract.proj_level
#check @PhaseTwo.DefectGood.Retract.incl_level_iff
#print axioms PhaseTwo.DefectGood.Retract.incl_level_iff
#check @PhaseTwo.DefectGood.Retract.labels
#print axioms PhaseTwo.DefectGood.Retract.labels
#check @PhaseTwo.DefectGood.Retract.mem_labels
#print axioms PhaseTwo.DefectGood.Retract.mem_labels
#check @PhaseTwo.DefectGood.Retract.liftLevel
#print axioms PhaseTwo.DefectGood.Retract.liftLevel
#check @PhaseTwo.DefectGood.Retract.row
#print axioms PhaseTwo.DefectGood.Retract.row
#check @PhaseTwo.DefectGood.Retract.row_mem
#print axioms PhaseTwo.DefectGood.Retract.row_mem
#check @PhaseTwo.DefectGood.Retract.proj_read
#print axioms PhaseTwo.DefectGood.Retract.proj_read
#check @PhaseTwo.DefectGood.Retract.row_range
#print axioms PhaseTwo.DefectGood.Retract.row_range
#check @PhaseTwo.DefectGood.Retract.block
#print axioms PhaseTwo.DefectGood.Retract.block
#check @PhaseTwo.DefectGood.Retract.good
#print axioms PhaseTwo.DefectGood.Retract.good
#check @PhaseTwo.DefectGood.SplitAlgebra
#print axioms PhaseTwo.DefectGood.SplitAlgebra
#check @PhaseTwo.DefectGood.SplitAlgebra.retract
#print axioms PhaseTwo.DefectGood.SplitAlgebra.retract
#check @PhaseTwo.DefectGood.SplitAlgebra.equivariant
#print axioms PhaseTwo.DefectGood.SplitAlgebra.equivariant
#check @PhaseTwo.DefectGood.SplitAlgebra.intertwines
#print axioms PhaseTwo.DefectGood.SplitAlgebra.intertwines
#check @PhaseTwo.DefectGood.SplitAlgebra.strong
#print axioms PhaseTwo.DefectGood.SplitAlgebra.strong
#check @PhaseTwo.DefectGood.FieldProjection
#print axioms PhaseTwo.DefectGood.FieldProjection
#check @PhaseTwo.DefectGood.FieldProjection.asSplit
#print axioms PhaseTwo.DefectGood.FieldProjection.asSplit
#check @PhaseTwo.DefectGood.involution_kernel
#print axioms PhaseTwo.DefectGood.involution_kernel
#check @PhaseTwo.DefectGood.involution_invariant
#print axioms PhaseTwo.DefectGood.involution_invariant
#check @PhaseTwo.DefectGood.involutionProjection
#print axioms PhaseTwo.DefectGood.involutionProjection
#check @PhaseTwo.DefectGood.involutionSplit
#print axioms PhaseTwo.DefectGood.involutionSplit
#check @PhaseTwo.DefectGood.tate_summand_good
#print axioms PhaseTwo.DefectGood.tate_summand_good
#check @PhaseTwo.DefectGood.tate_summand_strong
#print axioms PhaseTwo.DefectGood.tate_summand_strong
#check @PhaseTwo.DefectGood.Matches
#print axioms PhaseTwo.DefectGood.Matches
#check @PhaseTwo.DefectGood.Matches.symm
#print axioms PhaseTwo.DefectGood.Matches.symm
#check @PhaseTwo.DefectGood.Matches.maps
#print axioms PhaseTwo.DefectGood.Matches.maps
#check @PhaseTwo.DefectGood.Matches.equiv
#print axioms PhaseTwo.DefectGood.Matches.equiv
#check @PhaseTwo.DefectGood.Matches.equiv_apply
#print axioms PhaseTwo.DefectGood.Matches.equiv_apply
#check @PhaseTwo.DefectGood.Matches.rational
#print axioms PhaseTwo.DefectGood.Matches.rational
#check @PhaseTwo.DefectGood.normalizes_post
#print axioms PhaseTwo.DefectGood.normalizes_post
#check @PhaseTwo.DefectGood.SplitAlgebra.transport
#print axioms PhaseTwo.DefectGood.SplitAlgebra.transport
#check @PhaseTwo.DefectGood.PairMatches
#print axioms PhaseTwo.DefectGood.PairMatches
#check @PhaseTwo.DefectGood.pair_matches
#print axioms PhaseTwo.DefectGood.pair_matches
#check @PhaseTwo.DefectGood.matched_exp_pullback
#print axioms PhaseTwo.DefectGood.matched_exp_pullback
#check @PhaseTwo.DefectGood.matched_psi_pullback
#print axioms PhaseTwo.DefectGood.matched_psi_pullback
#check @PhaseTwo.DefectGood.cascade_matches
#print axioms PhaseTwo.DefectGood.cascade_matches
#check @PhaseTwo.DefectGood.GoodModel
#print axioms PhaseTwo.DefectGood.GoodModel
#check @PhaseTwo.DefectGood.good_model
#print axioms PhaseTwo.DefectGood.good_model
#check @PhaseTwo.DefectGood.cascade_rows
#print axioms PhaseTwo.DefectGood.cascade_rows
#check @PhaseTwo.DefectGood.involution_normalization
#print axioms PhaseTwo.DefectGood.involution_normalization
#check @PhaseTwo.DefectGood.Common
#print axioms PhaseTwo.DefectGood.Common
#check @PhaseTwo.DefectGood.common_normalization
#print axioms PhaseTwo.DefectGood.common_normalization
#check @PhaseTwo.DefectGood.cone_good_of_indep
#print axioms PhaseTwo.DefectGood.cone_good_of_indep
#check @PhaseTwo.DefectGood.cone_good_iff_indep
#print axioms PhaseTwo.DefectGood.cone_good_iff_indep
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
#check @PhaseTwo.Rep.arc_connected
#print axioms PhaseTwo.Rep.arc_connected
#check @PhaseTwo.Rep.lift_arc
#print axioms PhaseTwo.Rep.lift_arc
#check @PhaseTwo.Rep.tangent_image
#print axioms PhaseTwo.Rep.tangent_image
#check @PhaseTwo.Rep.IntegrationEquivariant
#print axioms PhaseTwo.Rep.IntegrationEquivariant
#check @PhaseTwo.Rep.IntegrationLines
#print axioms PhaseTwo.Rep.IntegrationLines
#check @PhaseTwo.Rep.levi_arc
#print axioms PhaseTwo.Rep.levi_arc
#check @PhaseTwo.Rep.cascade_line_unique
#print axioms PhaseTwo.Rep.cascade_line_unique
#check @PhaseTwo.Rep.lifted_equivariance
#print axioms PhaseTwo.Rep.lifted_equivariance
#check @PhaseTwo.Rep.unique_at_levi
#print axioms PhaseTwo.Rep.unique_at_levi
#check @PhaseTwo.Rep.expPoint_unique
#print axioms PhaseTwo.Rep.expPoint_unique
#check @PhaseTwo.Rep.unique_integration_arcs
#print axioms PhaseTwo.Rep.unique_integration_arcs
#check @PhaseTwo.Rep.IntegratesGroups
#print axioms PhaseTwo.Rep.IntegratesGroups
#check @PhaseTwo.Rep.IntegratesGroups.lines
#print axioms PhaseTwo.Rep.IntegratesGroups.lines
#check @PhaseTwo.Rep.canonical_integrates
#print axioms PhaseTwo.Rep.canonical_integrates
#check @PhaseTwo.Rep.integration_characterization
#print axioms PhaseTwo.Rep.integration_characterization
#check @PhaseTwo.Rep.unique_integration
#print axioms PhaseTwo.Rep.unique_integration
#check @PhaseTwo.Rep.integration_bijective
#print axioms PhaseTwo.Rep.integration_bijective
#check @PhaseTwo.Criteria.first_five
#print axioms PhaseTwo.Criteria.first_five
#check @PhaseTwo.Criteria.etale_of_contraction
#print axioms PhaseTwo.Criteria.etale_of_contraction
#check @PhaseTwo.Criteria.small_if_failure
#print axioms PhaseTwo.Criteria.small_if_failure
#check @PhaseTwo.Criteria.small_of_contraction
#print axioms PhaseTwo.Criteria.small_of_contraction
#check @PhaseTwo.Criteria.etale_of_stable
#print axioms PhaseTwo.Criteria.etale_of_stable
#check @PhaseTwo.Criteria.frobenius_image
#print axioms PhaseTwo.Criteria.frobenius_image
#check @PhaseTwo.Criteria.frobenius_invariants
#print axioms PhaseTwo.Criteria.frobenius_invariants
#check @PhaseTwo.Criteria.after_exp
#print axioms PhaseTwo.Criteria.after_exp
#check @PhaseTwo.Criteria.after_psi
#print axioms PhaseTwo.Criteria.after_psi
#check @PhaseTwo.Criteria.frobenius_exp
#print axioms PhaseTwo.Criteria.frobenius_exp
#check @PhaseTwo.Criteria.frobenius_psi
#print axioms PhaseTwo.Criteria.frobenius_psi
#check @CharTwo.PhaseTwo.AC.SectionWeight
#print axioms CharTwo.PhaseTwo.AC.SectionWeight
#check @CharTwo.PhaseTwo.AC.Extreme
#print axioms CharTwo.PhaseTwo.AC.Extreme
#check @CharTwo.PhaseTwo.AC.weyl_norm
#print axioms CharTwo.PhaseTwo.AC.weyl_norm
#check @CharTwo.PhaseTwo.AC.SectionWeight.lower
#print axioms CharTwo.PhaseTwo.AC.SectionWeight.lower
#check @CharTwo.PhaseTwo.AC.SectionWeight.bound
#print axioms CharTwo.PhaseTwo.AC.SectionWeight.bound
#check @CharTwo.PhaseTwo.AC.linePoly
#print axioms CharTwo.PhaseTwo.AC.linePoly
#check @CharTwo.PhaseTwo.AC.lineCoeff
#print axioms CharTwo.PhaseTwo.AC.lineCoeff
#check @CharTwo.PhaseTwo.AC.linePoly_eval
#print axioms CharTwo.PhaseTwo.AC.linePoly_eval
#check @CharTwo.PhaseTwo.AC.lineCoeff_eval
#print axioms CharTwo.PhaseTwo.AC.lineCoeff_eval
#check @CharTwo.PhaseTwo.AC.linePoly_zero
#print axioms CharTwo.PhaseTwo.AC.linePoly_zero
#check @CharTwo.PhaseTwo.AC.SectionWeight.line
#print axioms CharTwo.PhaseTwo.AC.SectionWeight.line
#check @CharTwo.PhaseTwo.AC.shift_norm
#print axioms CharTwo.PhaseTwo.AC.shift_norm
#check @CharTwo.PhaseTwo.AC.Truncated
#print axioms CharTwo.PhaseTwo.AC.Truncated
#check @CharTwo.PhaseTwo.AC.SectionWeight.truncate
#print axioms CharTwo.PhaseTwo.AC.SectionWeight.truncate
#check @CharTwo.PhaseTwo.AC.Extreme.plus_bound
#print axioms CharTwo.PhaseTwo.AC.Extreme.plus_bound
#check @CharTwo.PhaseTwo.AC.Extreme.minus_bound
#print axioms CharTwo.PhaseTwo.AC.Extreme.minus_bound
#check @CharTwo.PhaseTwo.AC.action_eval
#print axioms CharTwo.PhaseTwo.AC.action_eval
#check @CharTwo.PhaseTwo.AC.Truncated.coeff
#print axioms CharTwo.PhaseTwo.AC.Truncated.coeff
#check @CharTwo.PhaseTwo.AC.Truncated.constant
#print axioms CharTwo.PhaseTwo.AC.Truncated.constant
#check @CharTwo.PhaseTwo.AC.Truncated.linear
#print axioms CharTwo.PhaseTwo.AC.Truncated.linear
#check @CharTwo.PhaseTwo.AC.Truncated.quadratic
#print axioms CharTwo.PhaseTwo.AC.Truncated.quadratic
#check @CharTwo.PhaseTwo.AC.StringEdge
#print axioms CharTwo.PhaseTwo.AC.StringEdge
#check @CharTwo.PhaseTwo.AC.Neutral
#print axioms CharTwo.PhaseTwo.AC.Neutral
#check @CharTwo.PhaseTwo.AC.SectionWeight.scale
#print axioms CharTwo.PhaseTwo.AC.SectionWeight.scale
#check @CharTwo.PhaseTwo.AC.Extreme.fixed
#print axioms CharTwo.PhaseTwo.AC.Extreme.fixed
#check @CharTwo.PhaseTwo.AC.Extreme.reciprocal
#print axioms CharTwo.PhaseTwo.AC.Extreme.reciprocal
#check @CharTwo.PhaseTwo.AC.extend_action
#print axioms CharTwo.PhaseTwo.AC.extend_action
#check @CharTwo.PhaseTwo.AC.Extreme.reverse
#print axioms CharTwo.PhaseTwo.AC.Extreme.reverse
#check @CharTwo.PhaseTwo.AC.Extreme.step
#print axioms CharTwo.PhaseTwo.AC.Extreme.step
#check @CharTwo.PhaseTwo.AC.rootAt
#print axioms CharTwo.PhaseTwo.AC.rootAt
#check @CharTwo.PhaseTwo.AC.leftPreserves
#print axioms CharTwo.PhaseTwo.AC.leftPreserves
#check @CharTwo.PhaseTwo.AC.leftPreserves_of
#print axioms CharTwo.PhaseTwo.AC.leftPreserves_of
#check @CharTwo.PhaseTwo.AC.by_simple
#print axioms CharTwo.PhaseTwo.AC.by_simple
#check @CharTwo.PhaseTwo.AC.SectionWeight.at_one
#print axioms CharTwo.PhaseTwo.AC.SectionWeight.at_one
#check @CharTwo.PhaseTwo.AC.SectionWeight.neutral_zero
#print axioms CharTwo.PhaseTwo.AC.SectionWeight.neutral_zero
#check @CharTwo.PhaseTwo.AC.principal_extreme
#print axioms CharTwo.PhaseTwo.AC.principal_extreme
#check @CharTwo.PhaseTwo.AC.SpinFrame
#print axioms CharTwo.PhaseTwo.AC.SpinFrame
#check @CharTwo.PhaseTwo.AC.Fundamental
#print axioms CharTwo.PhaseTwo.AC.Fundamental
#check @CharTwo.PhaseTwo.AC.SpinOrder
#print axioms CharTwo.PhaseTwo.AC.SpinOrder
#check @CharTwo.PhaseTwo.AC.SpinWeight
#print axioms CharTwo.PhaseTwo.AC.SpinWeight
#check @CharTwo.PhaseTwo.AC.CentralWeight
#print axioms CharTwo.PhaseTwo.AC.CentralWeight
#check @CharTwo.PhaseTwo.AC.Separates
#print axioms CharTwo.PhaseTwo.AC.Separates
#check @CharTwo.PhaseTwo.AC.SpinData
#print axioms CharTwo.PhaseTwo.AC.SpinData
#check @CharTwo.PhaseTwo.AC.Hexagon
#print axioms CharTwo.PhaseTwo.AC.Hexagon
#check @CharTwo.PhaseTwo.AC.commutes_signed
#print axioms CharTwo.PhaseTwo.AC.commutes_signed
#check @CharTwo.PhaseTwo.AC.commute_at
#print axioms CharTwo.PhaseTwo.AC.commute_at
#check @CharTwo.PhaseTwo.AC.corner
#print axioms CharTwo.PhaseTwo.AC.corner
#check @CharTwo.PhaseTwo.AC.Letter
#print axioms CharTwo.PhaseTwo.AC.Letter
#check @CharTwo.PhaseTwo.AC.Vec
#print axioms CharTwo.PhaseTwo.AC.Vec
#check @CharTwo.PhaseTwo.AC.Word
#print axioms CharTwo.PhaseTwo.AC.Word
#check @CharTwo.PhaseTwo.AC.form
#print axioms CharTwo.PhaseTwo.AC.form
#check @CharTwo.PhaseTwo.AC.lastVector
#print axioms CharTwo.PhaseTwo.AC.lastVector
#check @CharTwo.PhaseTwo.AC.Letter.act
#print axioms CharTwo.PhaseTwo.AC.Letter.act
#check @CharTwo.PhaseTwo.AC.play
#print axioms CharTwo.PhaseTwo.AC.play
#check @CharTwo.PhaseTwo.AC.mapWord
#print axioms CharTwo.PhaseTwo.AC.mapWord
#check @CharTwo.PhaseTwo.AC.testColumn
#print axioms CharTwo.PhaseTwo.AC.testColumn
#check @CharTwo.PhaseTwo.AC.play_append
#print axioms CharTwo.PhaseTwo.AC.play_append
#check @CharTwo.PhaseTwo.AC.Letter.form
#print axioms CharTwo.PhaseTwo.AC.Letter.form
#check @CharTwo.PhaseTwo.AC.Generators
#print axioms CharTwo.PhaseTwo.AC.Generators
#check @CharTwo.PhaseTwo.AC.evaluate
#print axioms CharTwo.PhaseTwo.AC.evaluate
#check @CharTwo.PhaseTwo.AC.Generators.Column
#print axioms CharTwo.PhaseTwo.AC.Generators.Column
#check @CharTwo.PhaseTwo.AC.Generators.Fixed
#print axioms CharTwo.PhaseTwo.AC.Generators.Fixed
#check @CharTwo.PhaseTwo.AC.Generators.Detects
#print axioms CharTwo.PhaseTwo.AC.Generators.Detects
#check @CharTwo.PhaseTwo.AC.Generators.Kernel
#print axioms CharTwo.PhaseTwo.AC.Generators.Kernel
#check @CharTwo.PhaseTwo.AC.Generators.product
#print axioms CharTwo.PhaseTwo.AC.Generators.product
#check @CharTwo.PhaseTwo.AC.Generators.product_natural
#print axioms CharTwo.PhaseTwo.AC.Generators.product_natural
#check @CharTwo.PhaseTwo.AC.Generators.Column.product
#print axioms CharTwo.PhaseTwo.AC.Generators.Column.product
#check @CharTwo.PhaseTwo.AC.Generators.Fixed.product
#print axioms CharTwo.PhaseTwo.AC.Generators.Fixed.product
#check @CharTwo.PhaseTwo.AC.Generators.ratio
#print axioms CharTwo.PhaseTwo.AC.Generators.ratio
#check @CharTwo.PhaseTwo.AC.Generators.ratio_natural
#print axioms CharTwo.PhaseTwo.AC.Generators.ratio_natural
#check @CharTwo.PhaseTwo.AC.Generators.Column.ratio
#print axioms CharTwo.PhaseTwo.AC.Generators.Column.ratio
#check @CharTwo.PhaseTwo.AC.Generators.Fixed.ratio
#print axioms CharTwo.PhaseTwo.AC.Generators.Fixed.ratio
#check @CharTwo.PhaseTwo.AC.Generators.ratio_compare
#print axioms CharTwo.PhaseTwo.AC.Generators.ratio_compare
#check @CharTwo.PhaseTwo.AC.Generators.ratio_square
#print axioms CharTwo.PhaseTwo.AC.Generators.ratio_square
#check @CharTwo.PhaseTwo.AC.Generators.Detects.double
#print axioms CharTwo.PhaseTwo.AC.Generators.Detects.double
#check @CharTwo.PhaseTwo.AC.Generators.Detects.powers
#print axioms CharTwo.PhaseTwo.AC.Generators.Detects.powers
#check @CharTwo.PhaseTwo.AC.Generators.Detects.nil
#print axioms CharTwo.PhaseTwo.AC.Generators.Detects.nil
#check @CharTwo.PhaseTwo.AC.atScalar
#print axioms CharTwo.PhaseTwo.AC.atScalar
#check @CharTwo.PhaseTwo.AC.atScalar_apply
#print axioms CharTwo.PhaseTwo.AC.atScalar_apply
#check @CharTwo.PhaseTwo.AC.Generators.Detects.curve
#print axioms CharTwo.PhaseTwo.AC.Generators.Detects.curve
#check @CharTwo.PhaseTwo.AC.SquareExtension
#print axioms CharTwo.PhaseTwo.AC.SquareExtension
#check @CharTwo.PhaseTwo.AC.quartic_extension
#print axioms CharTwo.PhaseTwo.AC.quartic_extension
#check @CharTwo.PhaseTwo.AC.SquareExtension.point_injective
#print axioms CharTwo.PhaseTwo.AC.SquareExtension.point_injective
#check @CharTwo.PhaseTwo.AC.SquareExtension.point
#print axioms CharTwo.PhaseTwo.AC.SquareExtension.point
#check @CharTwo.PhaseTwo.AC.SquareExtension.congruent
#print axioms CharTwo.PhaseTwo.AC.SquareExtension.congruent
#check @CharTwo.PhaseTwo.AC.Generators.Detects.descend
#print axioms CharTwo.PhaseTwo.AC.Generators.Detects.descend
#check @CharTwo.PhaseTwo.AC.nShort
#print axioms CharTwo.PhaseTwo.AC.nShort
#check @CharTwo.PhaseTwo.AC.nLong
#print axioms CharTwo.PhaseTwo.AC.nLong
#check @CharTwo.PhaseTwo.AC.rootShort
#print axioms CharTwo.PhaseTwo.AC.rootShort
#check @CharTwo.PhaseTwo.AC.root13
#print axioms CharTwo.PhaseTwo.AC.root13
#check @CharTwo.PhaseTwo.AC.root12
#print axioms CharTwo.PhaseTwo.AC.root12
#check @CharTwo.PhaseTwo.AC.rootNeg12
#print axioms CharTwo.PhaseTwo.AC.rootNeg12
#check @CharTwo.PhaseTwo.AC.unipotentWord
#print axioms CharTwo.PhaseTwo.AC.unipotentWord
#check @CharTwo.PhaseTwo.AC.twistingWord
#print axioms CharTwo.PhaseTwo.AC.twistingWord
#check @CharTwo.PhaseTwo.AC.folded
#print axioms CharTwo.PhaseTwo.AC.folded
#check @CharTwo.PhaseTwo.AC.shearWord
#print axioms CharTwo.PhaseTwo.AC.shearWord
#check @CharTwo.PhaseTwo.AC.map_folded
#print axioms CharTwo.PhaseTwo.AC.map_folded
#check @CharTwo.PhaseTwo.AC.map_shearWord
#print axioms CharTwo.PhaseTwo.AC.map_shearWord
#check @CharTwo.PhaseTwo.AC.letter_squared
#print axioms CharTwo.PhaseTwo.AC.letter_squared
#check @CharTwo.PhaseTwo.AC.play_reverse
#print axioms CharTwo.PhaseTwo.AC.play_reverse
#check @CharTwo.PhaseTwo.AC.reverse_play
#print axioms CharTwo.PhaseTwo.AC.reverse_play
#check @CharTwo.PhaseTwo.AC.short_reflection
#print axioms CharTwo.PhaseTwo.AC.short_reflection
#check @CharTwo.PhaseTwo.AC.long_reflection
#print axioms CharTwo.PhaseTwo.AC.long_reflection
#check @CharTwo.PhaseTwo.AC.short_action
#print axioms CharTwo.PhaseTwo.AC.short_action
#check @CharTwo.PhaseTwo.AC.long13_action
#print axioms CharTwo.PhaseTwo.AC.long13_action
#check @CharTwo.PhaseTwo.AC.long12_action
#print axioms CharTwo.PhaseTwo.AC.long12_action
#check @CharTwo.PhaseTwo.AC.negative12_action
#print axioms CharTwo.PhaseTwo.AC.negative12_action
#check @CharTwo.PhaseTwo.AC.move
#print axioms CharTwo.PhaseTwo.AC.move
#check @CharTwo.PhaseTwo.AC.octShift
#print axioms CharTwo.PhaseTwo.AC.octShift
#check @CharTwo.PhaseTwo.AC.twist
#print axioms CharTwo.PhaseTwo.AC.twist
#check @CharTwo.PhaseTwo.AC.unipotent_action
#print axioms CharTwo.PhaseTwo.AC.unipotent_action
#check @CharTwo.PhaseTwo.AC.unipotent_twice
#print axioms CharTwo.PhaseTwo.AC.unipotent_twice
#check @CharTwo.PhaseTwo.AC.play_zero
#print axioms CharTwo.PhaseTwo.AC.play_zero
#check @CharTwo.PhaseTwo.AC.play_twice
#print axioms CharTwo.PhaseTwo.AC.play_twice
#check @CharTwo.PhaseTwo.AC.twisting_action
#print axioms CharTwo.PhaseTwo.AC.twisting_action
#check @CharTwo.PhaseTwo.AC.twist_move
#print axioms CharTwo.PhaseTwo.AC.twist_move
#check @CharTwo.PhaseTwo.AC.Generators.fold
#print axioms CharTwo.PhaseTwo.AC.Generators.fold
#check @CharTwo.PhaseTwo.AC.Generators.fold_map
#print axioms CharTwo.PhaseTwo.AC.Generators.fold_map
#check @CharTwo.PhaseTwo.AC.Generators.fold_zero
#print axioms CharTwo.PhaseTwo.AC.Generators.fold_zero
#check @CharTwo.PhaseTwo.AC.Generators.Detects.square
#print axioms CharTwo.PhaseTwo.AC.Generators.Detects.square
#check @CharTwo.PhaseTwo.AC.Generators.shear
#print axioms CharTwo.PhaseTwo.AC.Generators.shear
#check @CharTwo.PhaseTwo.AC.Generators.Detects.shear_square
#print axioms CharTwo.PhaseTwo.AC.Generators.Detects.shear_square
#check @CharTwo.PhaseTwo.AC.Generators.shear_map
#print axioms CharTwo.PhaseTwo.AC.Generators.shear_map
#check @CharTwo.PhaseTwo.AC.evaluate_one
#print axioms CharTwo.PhaseTwo.AC.evaluate_one
#check @CharTwo.PhaseTwo.AC.evaluate_extend
#print axioms CharTwo.PhaseTwo.AC.evaluate_extend
#check @CharTwo.PhaseTwo.AC.testColumn_map
#print axioms CharTwo.PhaseTwo.AC.testColumn_map
#check @CharTwo.PhaseTwo.AC.polar1
#print axioms CharTwo.PhaseTwo.AC.polar1
#check @CharTwo.PhaseTwo.AC.polar2
#print axioms CharTwo.PhaseTwo.AC.polar2
#check @CharTwo.PhaseTwo.AC.polar3
#print axioms CharTwo.PhaseTwo.AC.polar3
#check @CharTwo.PhaseTwo.AC.polar4
#print axioms CharTwo.PhaseTwo.AC.polar4
#check @CharTwo.PhaseTwo.AC.shearAt
#print axioms CharTwo.PhaseTwo.AC.shearAt
#check @CharTwo.PhaseTwo.AC.twist_polar
#print axioms CharTwo.PhaseTwo.AC.twist_polar
#check @CharTwo.PhaseTwo.AC.shear_squared
#print axioms CharTwo.PhaseTwo.AC.shear_squared
#check @CharTwo.PhaseTwo.AC.shear_twist
#print axioms CharTwo.PhaseTwo.AC.shear_twist
#check @CharTwo.PhaseTwo.AC.scaled_parameter
#print axioms CharTwo.PhaseTwo.AC.scaled_parameter
#check @CharTwo.PhaseTwo.AC.shear_relation
#print axioms CharTwo.PhaseTwo.AC.shear_relation
#check @CharTwo.PhaseTwo.AC.universal_shear
#print axioms CharTwo.PhaseTwo.AC.universal_shear
#check @CharTwo.PhaseTwo.AC.firstFour
#print axioms CharTwo.PhaseTwo.AC.firstFour
#check @CharTwo.PhaseTwo.AC.secondFour
#print axioms CharTwo.PhaseTwo.AC.secondFour
#check @CharTwo.PhaseTwo.AC.quad_column
#print axioms CharTwo.PhaseTwo.AC.quad_column
#check @CharTwo.PhaseTwo.AC.nonempty_test
#print axioms CharTwo.PhaseTwo.AC.nonempty_test
#check @CharTwo.PhaseTwo.AC.play_shear
#print axioms CharTwo.PhaseTwo.AC.play_shear
#check @CharTwo.PhaseTwo.AC.play_desc
#print axioms CharTwo.PhaseTwo.AC.play_desc
#check @CharTwo.PhaseTwo.AC.play_column
#print axioms CharTwo.PhaseTwo.AC.play_column
#check @CharTwo.PhaseTwo.AC.shear_relation_map
#print axioms CharTwo.PhaseTwo.AC.shear_relation_map
#check @CharTwo.PhaseTwo.AC.Generators.compare_shear
#print axioms CharTwo.PhaseTwo.AC.Generators.compare_shear
#check @CharTwo.PhaseTwo.AC.Generators.Column.shear_eval
#print axioms CharTwo.PhaseTwo.AC.Generators.Column.shear_eval
#check @CharTwo.PhaseTwo.AC.Generators.Detects.realize
#print axioms CharTwo.PhaseTwo.AC.Generators.Detects.realize
#check @CharTwo.PhaseTwo.AC.Generators.Detects.test
#print axioms CharTwo.PhaseTwo.AC.Generators.Detects.test
#check @CharTwo.PhaseTwo.AC.Generators.Detects.rationalTest
#print axioms CharTwo.PhaseTwo.AC.Generators.Detects.rationalTest
#check @CharTwo.PhaseTwo.AC.testGeneric
#print axioms CharTwo.PhaseTwo.AC.testGeneric
#check @CharTwo.PhaseTwo.AC.specialize
#print axioms CharTwo.PhaseTwo.AC.specialize
#check @CharTwo.PhaseTwo.AC.specialize_X
#print axioms CharTwo.PhaseTwo.AC.specialize_X
#check @CharTwo.PhaseTwo.AC.specialize_generic
#print axioms CharTwo.PhaseTwo.AC.specialize_generic
#check @CharTwo.PhaseTwo.AC.generic_ext
#print axioms CharTwo.PhaseTwo.AC.generic_ext
#check @CharTwo.PhaseTwo.AC.Letter.eval_map
#print axioms CharTwo.PhaseTwo.AC.Letter.eval_map
#check @CharTwo.PhaseTwo.AC.Generators.FieldColumn
#print axioms CharTwo.PhaseTwo.AC.Generators.FieldColumn
#check @CharTwo.PhaseTwo.AC.Generators.FieldFixed
#print axioms CharTwo.PhaseTwo.AC.Generators.FieldFixed
#check @CharTwo.PhaseTwo.AC.Generators.FieldFixed.fixed
#print axioms CharTwo.PhaseTwo.AC.Generators.FieldFixed.fixed
#check @CharTwo.PhaseTwo.AC.Generators.FieldColumn.column
#print axioms CharTwo.PhaseTwo.AC.Generators.FieldColumn.column
#check @CharTwo.PhaseTwo.AC.rootElement
#print axioms CharTwo.PhaseTwo.AC.rootElement
#check @CharTwo.PhaseTwo.AC.signedElement
#print axioms CharTwo.PhaseTwo.AC.signedElement
#check @CharTwo.PhaseTwo.AC.outerWord
#print axioms CharTwo.PhaseTwo.AC.outerWord
#check @CharTwo.PhaseTwo.AC.rootElement_map
#print axioms CharTwo.PhaseTwo.AC.rootElement_map
#check @CharTwo.PhaseTwo.AC.rootElement_k
#print axioms CharTwo.PhaseTwo.AC.rootElement_k
#check @CharTwo.PhaseTwo.AC.signedElement_map
#print axioms CharTwo.PhaseTwo.AC.signedElement_map
#check @CharTwo.PhaseTwo.AC.outerWord_map
#print axioms CharTwo.PhaseTwo.AC.outerWord_map
#check @CharTwo.PhaseTwo.AC.generators
#print axioms CharTwo.PhaseTwo.AC.generators
#check @CharTwo.PhaseTwo.AC.gen_short_minus
#print axioms CharTwo.PhaseTwo.AC.gen_short_minus
#check @CharTwo.PhaseTwo.AC.gen_short_plus
#print axioms CharTwo.PhaseTwo.AC.gen_short_plus
#check @CharTwo.PhaseTwo.AC.gen_long_minus
#print axioms CharTwo.PhaseTwo.AC.gen_long_minus
#check @CharTwo.PhaseTwo.AC.gen_long_plus
#print axioms CharTwo.PhaseTwo.AC.gen_long_plus
#check @CharTwo.PhaseTwo.AC.act_eval
#print axioms CharTwo.PhaseTwo.AC.act_eval
#check @CharTwo.PhaseTwo.AC.neutral_fixed
#print axioms CharTwo.PhaseTwo.AC.neutral_fixed
#check @CharTwo.PhaseTwo.AC.ChecksTorus
#print axioms CharTwo.PhaseTwo.AC.ChecksTorus
#check @CharTwo.PhaseTwo.AC.ChecksTorus.pair
#print axioms CharTwo.PhaseTwo.AC.ChecksTorus.pair
#check @CharTwo.PhaseTwo.AC.ChecksTorus.root
#print axioms CharTwo.PhaseTwo.AC.ChecksTorus.root
#check @CharTwo.PhaseTwo.AC.ChecksTorus.zero
#print axioms CharTwo.PhaseTwo.AC.ChecksTorus.zero
#check @CharTwo.PhaseTwo.AC.Blind
#print axioms CharTwo.PhaseTwo.AC.Blind
#check @CharTwo.PhaseTwo.AC.Visible
#print axioms CharTwo.PhaseTwo.AC.Visible
#check @CharTwo.PhaseTwo.AC.invisible
#print axioms CharTwo.PhaseTwo.AC.invisible
#check @CharTwo.PhaseTwo.AC.invisible_stable
#print axioms CharTwo.PhaseTwo.AC.invisible_stable
#check @CharTwo.PhaseTwo.AC.invisible_kills
#print axioms CharTwo.PhaseTwo.AC.invisible_kills
#check @CharTwo.PhaseTwo.AC.eval_shiftR
#print axioms CharTwo.PhaseTwo.AC.eval_shiftR
#check @CharTwo.PhaseTwo.AC.Generators.FieldColumn.right
#print axioms CharTwo.PhaseTwo.AC.Generators.FieldColumn.right
#check @CharTwo.PhaseTwo.AC.Generators.FieldFixed.right
#print axioms CharTwo.PhaseTwo.AC.Generators.FieldFixed.right
#check @CharTwo.PhaseTwo.AC.orbit_induction
#print axioms CharTwo.PhaseTwo.AC.orbit_induction
#check @CharTwo.PhaseTwo.AC.ColumnOrbit
#print axioms CharTwo.PhaseTwo.AC.ColumnOrbit
#check @CharTwo.PhaseTwo.AC.ColumnOrbit.visible
#print axioms CharTwo.PhaseTwo.AC.ColumnOrbit.visible
#check @CharTwo.PhaseTwo.AC.visible_central
#print axioms CharTwo.PhaseTwo.AC.visible_central
#check @CharTwo.PhaseTwo.AC.Realization
#print axioms CharTwo.PhaseTwo.AC.Realization
#check @CharTwo.PhaseTwo.AC.from_columns
#print axioms CharTwo.PhaseTwo.AC.from_columns
#check @CharTwo.PhaseTwo.AC.spinWeights
#print axioms CharTwo.PhaseTwo.AC.spinWeights
#check @CharTwo.PhaseTwo.AC.coincide
#print axioms CharTwo.PhaseTwo.AC.coincide
#check @CharTwo.PhaseTwo.AC.Marks
#print axioms CharTwo.PhaseTwo.AC.Marks
#check @CharTwo.PhaseTwo.AC.Profiles
#print axioms CharTwo.PhaseTwo.AC.Profiles
#check @CharTwo.PhaseTwo.AC.entry_pair
#print axioms CharTwo.PhaseTwo.AC.entry_pair
#check @CharTwo.PhaseTwo.AC.edge_ne
#print axioms CharTwo.PhaseTwo.AC.edge_ne
#check @CharTwo.PhaseTwo.AC.SpinFrame.profiles
#print axioms CharTwo.PhaseTwo.AC.SpinFrame.profiles
#check @CharTwo.PhaseTwo.AC.Fundamental.dominant
#print axioms CharTwo.PhaseTwo.AC.Fundamental.dominant
#check @CharTwo.PhaseTwo.AC.spin_square
#print axioms CharTwo.PhaseTwo.AC.spin_square
#check @CharTwo.PhaseTwo.AC.SpinTable
#print axioms CharTwo.PhaseTwo.AC.SpinTable
#check @CharTwo.PhaseTwo.AC.SpinFamily
#print axioms CharTwo.PhaseTwo.AC.SpinFamily
#check @CharTwo.PhaseTwo.AC.SpinFrame.table
#print axioms CharTwo.PhaseTwo.AC.SpinFrame.table
#check @CharTwo.PhaseTwo.AC.SpinFrame.family
#print axioms CharTwo.PhaseTwo.AC.SpinFrame.family
#check @CharTwo.PhaseTwo.AC.Piece
#print axioms CharTwo.PhaseTwo.AC.Piece
#check @CharTwo.PhaseTwo.AC.Piece.act
#print axioms CharTwo.PhaseTwo.AC.Piece.act
#check @CharTwo.PhaseTwo.AC.Piece.zero
#print axioms CharTwo.PhaseTwo.AC.Piece.zero
#check @CharTwo.PhaseTwo.AC.Piece.form
#print axioms CharTwo.PhaseTwo.AC.Piece.form
#check @CharTwo.PhaseTwo.AC.sample
#print axioms CharTwo.PhaseTwo.AC.sample
#check @CharTwo.PhaseTwo.AC.Rule
#print axioms CharTwo.PhaseTwo.AC.Rule
#check @CharTwo.PhaseTwo.AC.Rule.plus
#print axioms CharTwo.PhaseTwo.AC.Rule.plus
#check @CharTwo.PhaseTwo.AC.Rule.minus
#print axioms CharTwo.PhaseTwo.AC.Rule.minus
#check @CharTwo.PhaseTwo.AC.SpinTable.first
#print axioms CharTwo.PhaseTwo.AC.SpinTable.first
#check @CharTwo.PhaseTwo.AC.SpinTable.middle
#print axioms CharTwo.PhaseTwo.AC.SpinTable.middle
#check @CharTwo.PhaseTwo.AC.SpinTable.third
#print axioms CharTwo.PhaseTwo.AC.SpinTable.third
#check @CharTwo.PhaseTwo.AC.SpinTable.fourth
#print axioms CharTwo.PhaseTwo.AC.SpinTable.fourth
#check @CharTwo.PhaseTwo.AC.SpinTable.merged
#print axioms CharTwo.PhaseTwo.AC.SpinTable.merged
#check @CharTwo.PhaseTwo.AC.SpinTable.rule
#print axioms CharTwo.PhaseTwo.AC.SpinTable.rule
#check @CharTwo.PhaseTwo.AC.fold_0
#print axioms CharTwo.PhaseTwo.AC.fold_0
#check @CharTwo.PhaseTwo.AC.fold_1
#print axioms CharTwo.PhaseTwo.AC.fold_1
#check @CharTwo.PhaseTwo.AC.fold_2
#print axioms CharTwo.PhaseTwo.AC.fold_2
#check @CharTwo.PhaseTwo.AC.fold_3
#print axioms CharTwo.PhaseTwo.AC.fold_3
#check @CharTwo.PhaseTwo.AC.SpinTable.column
#print axioms CharTwo.PhaseTwo.AC.SpinTable.column
#check @CharTwo.PhaseTwo.AC.sample_eq_zero
#print axioms CharTwo.PhaseTwo.AC.sample_eq_zero
#check @CharTwo.PhaseTwo.AC.SpinFamily.orbit
#print axioms CharTwo.PhaseTwo.AC.SpinFamily.orbit
#check @CharTwo.PhaseTwo.AC.spin_lesser
#print axioms CharTwo.PhaseTwo.AC.spin_lesser
#check @CharTwo.PhaseTwo.AC.SpinFamily.initial
#print axioms CharTwo.PhaseTwo.AC.SpinFamily.initial
#check @CharTwo.PhaseTwo.AC.SectionWeight.left_scale
#print axioms CharTwo.PhaseTwo.AC.SectionWeight.left_scale
#check @CharTwo.PhaseTwo.AC.SpinFamily.torus
#print axioms CharTwo.PhaseTwo.AC.SpinFamily.torus
#check @CharTwo.PhaseTwo.AC.SpinFamily.isotropic
#print axioms CharTwo.PhaseTwo.AC.SpinFamily.isotropic
#check @CharTwo.PhaseTwo.AC.spin_realization
#print axioms CharTwo.PhaseTwo.AC.spin_realization
#check @CharTwo.PhaseTwo.AC.SpinData.test
#print axioms CharTwo.PhaseTwo.AC.SpinData.test
#check @CharTwo.PhaseTwo.AC.shortTop
#print axioms CharTwo.PhaseTwo.AC.shortTop
#check @CharTwo.PhaseTwo.AC.hexWeight
#print axioms CharTwo.PhaseTwo.AC.hexWeight
#check @CharTwo.PhaseTwo.AC.Hexagon.ne
#print axioms CharTwo.PhaseTwo.AC.Hexagon.ne
#check @CharTwo.PhaseTwo.AC.Hexagon.sm
#print axioms CharTwo.PhaseTwo.AC.Hexagon.sm
#check @CharTwo.PhaseTwo.AC.Hexagon.ms
#print axioms CharTwo.PhaseTwo.AC.Hexagon.ms
#check @CharTwo.PhaseTwo.AC.diag_pair
#print axioms CharTwo.PhaseTwo.AC.diag_pair
#check @CharTwo.PhaseTwo.AC.Hexagon.top_s
#print axioms CharTwo.PhaseTwo.AC.Hexagon.top_s
#check @CharTwo.PhaseTwo.AC.Hexagon.top_m
#print axioms CharTwo.PhaseTwo.AC.Hexagon.top_m
#check @CharTwo.PhaseTwo.AC.Hexagon.top_nonzero
#print axioms CharTwo.PhaseTwo.AC.Hexagon.top_nonzero
#check @CharTwo.PhaseTwo.AC.Hexagon.fundamental
#print axioms CharTwo.PhaseTwo.AC.Hexagon.fundamental
#check @CharTwo.PhaseTwo.AC.Hexagon.separates
#print axioms CharTwo.PhaseTwo.AC.Hexagon.separates
#check @CharTwo.PhaseTwo.AC.Hexagon.root
#print axioms CharTwo.PhaseTwo.AC.Hexagon.root
#check @CharTwo.PhaseTwo.AC.Hexagon.longer
#print axioms CharTwo.PhaseTwo.AC.Hexagon.longer
#check @CharTwo.PhaseTwo.AC.quadratic_fixed
#print axioms CharTwo.PhaseTwo.AC.quadratic_fixed
#check @CharTwo.PhaseTwo.AC.quadratic_reverse
#print axioms CharTwo.PhaseTwo.AC.quadratic_reverse
#check @CharTwo.PhaseTwo.AC.SectionWeight.large
#print axioms CharTwo.PhaseTwo.AC.SectionWeight.large
#check @CharTwo.PhaseTwo.AC.Hexagon.quadratic
#print axioms CharTwo.PhaseTwo.AC.Hexagon.quadratic
#check @CharTwo.PhaseTwo.AC.HexTable
#print axioms CharTwo.PhaseTwo.AC.HexTable
#check @CharTwo.PhaseTwo.AC.HexFamily
#print axioms CharTwo.PhaseTwo.AC.HexFamily
#check @CharTwo.PhaseTwo.AC.Hexagon.family
#print axioms CharTwo.PhaseTwo.AC.Hexagon.family
#check @CharTwo.PhaseTwo.AC.hex_lesser
#print axioms CharTwo.PhaseTwo.AC.hex_lesser
#check @CharTwo.PhaseTwo.AC.HexFamily.initial
#print axioms CharTwo.PhaseTwo.AC.HexFamily.initial
#check @CharTwo.PhaseTwo.AC.SectionWeight.ad
#print axioms CharTwo.PhaseTwo.AC.SectionWeight.ad
#check @CharTwo.PhaseTwo.AC.SectionWeight.tangent
#print axioms CharTwo.PhaseTwo.AC.SectionWeight.tangent
#check @CharTwo.PhaseTwo.AC.SectionWeight.no_jet
#print axioms CharTwo.PhaseTwo.AC.SectionWeight.no_jet
#check @CharTwo.PhaseTwo.AC.square_velocity
#print axioms CharTwo.PhaseTwo.AC.square_velocity
#check @CharTwo.PhaseTwo.AC.translated_square
#print axioms CharTwo.PhaseTwo.AC.translated_square
#check @CharTwo.PhaseTwo.AC.six
#print axioms CharTwo.PhaseTwo.AC.six
#check @CharTwo.PhaseTwo.AC.left_mul
#print axioms CharTwo.PhaseTwo.AC.left_mul
#check @CharTwo.PhaseTwo.AC.left_sq
#print axioms CharTwo.PhaseTwo.AC.left_sq
#check @CharTwo.PhaseTwo.AC.HexFamily.torus
#print axioms CharTwo.PhaseTwo.AC.HexFamily.torus
#check @CharTwo.PhaseTwo.AC.HexTable.short
#print axioms CharTwo.PhaseTwo.AC.HexTable.short
#check @CharTwo.PhaseTwo.AC.HexTable.long
#print axioms CharTwo.PhaseTwo.AC.HexTable.long
#check @CharTwo.PhaseTwo.AC.square_step
#print axioms CharTwo.PhaseTwo.AC.square_step
#check @CharTwo.PhaseTwo.AC.HexFamily.square
#print axioms CharTwo.PhaseTwo.AC.HexFamily.square
#check @CharTwo.PhaseTwo.AC.fill
#print axioms CharTwo.PhaseTwo.AC.fill
#check @CharTwo.PhaseTwo.AC.equal_squares
#print axioms CharTwo.PhaseTwo.AC.equal_squares
#check @CharTwo.PhaseTwo.AC.HexTable.middle
#print axioms CharTwo.PhaseTwo.AC.HexTable.middle
#check @CharTwo.PhaseTwo.AC.HexTable.column
#print axioms CharTwo.PhaseTwo.AC.HexTable.column
#check @CharTwo.PhaseTwo.AC.HexFamily.fill_initial
#print axioms CharTwo.PhaseTwo.AC.HexFamily.fill_initial
#check @CharTwo.PhaseTwo.AC.fill_form
#print axioms CharTwo.PhaseTwo.AC.fill_form
#check @CharTwo.PhaseTwo.AC.spin_ne
#print axioms CharTwo.PhaseTwo.AC.spin_ne
#check @CharTwo.PhaseTwo.AC.SpinFrame.swap
#print axioms CharTwo.PhaseTwo.AC.SpinFrame.swap
#check @CharTwo.PhaseTwo.AC.SpinFrame.leaf
#print axioms CharTwo.PhaseTwo.AC.SpinFrame.leaf
#check @CharTwo.PhaseTwo.AC.SpinFrame.middle
#print axioms CharTwo.PhaseTwo.AC.SpinFrame.middle
#check @CharTwo.PhaseTwo.AC.twiceSpin
#print axioms CharTwo.PhaseTwo.AC.twiceSpin
#check @CharTwo.PhaseTwo.AC.SpinFrame.twice
#print axioms CharTwo.PhaseTwo.AC.SpinFrame.twice
#check @CharTwo.PhaseTwo.AC.SpinFrame.first
#print axioms CharTwo.PhaseTwo.AC.SpinFrame.first
#check @CharTwo.PhaseTwo.AC.SpinFrame.middle_weight
#print axioms CharTwo.PhaseTwo.AC.SpinFrame.middle_weight
#check @CharTwo.PhaseTwo.AC.SpinFrame.last_weight
#print axioms CharTwo.PhaseTwo.AC.SpinFrame.last_weight
#check @CharTwo.PhaseTwo.AC.fundamental_separates
#print axioms CharTwo.PhaseTwo.AC.fundamental_separates
#check @CharTwo.PhaseTwo.AC.SpinFrame.separates
#print axioms CharTwo.PhaseTwo.AC.SpinFrame.separates
#check @CharTwo.PhaseTwo.AC.spinOrderList
#print axioms CharTwo.PhaseTwo.AC.spinOrderList
#check @CharTwo.PhaseTwo.AC.spin_order
#print axioms CharTwo.PhaseTwo.AC.spin_order
#check @CharTwo.PhaseTwo.AC.SpinFrame.data
#print axioms CharTwo.PhaseTwo.AC.SpinFrame.data
#check @CharTwo.PhaseTwo.AC.cases_of_small
#print axioms CharTwo.PhaseTwo.AC.cases_of_small
#check @CharTwo.PhaseTwo.AC.small_cases
#print axioms CharTwo.PhaseTwo.AC.small_cases
#check @CharTwo.PhaseTwo.AC.HexFamily.orbit
#print axioms CharTwo.PhaseTwo.AC.HexFamily.orbit
#check @CharTwo.PhaseTwo.AC.Hexagon.realization
#print axioms CharTwo.PhaseTwo.AC.Hexagon.realization
#check @CharTwo.PhaseTwo.AC.Hexagon.test
#print axioms CharTwo.PhaseTwo.AC.Hexagon.test
#check @CharTwo.PhaseTwo.AC.small_test
#print axioms CharTwo.PhaseTwo.AC.small_test
#check @PhaseTwo.Criteria.of_contraction
#print axioms PhaseTwo.Criteria.of_contraction
#check @PhaseTwo.Criteria.GoodNormalization
#print axioms PhaseTwo.Criteria.GoodNormalization
#check @PhaseTwo.Criteria.normalized_iff
#print axioms PhaseTwo.Criteria.normalized_iff
#check @PhaseTwo.Criteria.absolute_of_contraction
#print axioms PhaseTwo.Criteria.absolute_of_contraction
#check @PhaseTwo.theoremD_field
#print axioms PhaseTwo.theoremD_field
#check @PhaseTwo.theoremD
#print axioms PhaseTwo.theoremD
#check @PhaseTwo.theoremD_integration
#print axioms PhaseTwo.theoremD_integration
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
