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
import PhaseTwo.OrbitRows
import PhaseTwo.OrbitUpper
import PhaseTwo.OrbitGood
import PhaseTwo.OrbitModel
import PhaseTwo.OrbitImage
import PhaseTwo.OrbitPair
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
import PhaseTwo.RepSigns
import PhaseTwo.RepDifferences
import PhaseTwo.RepOrder
import PhaseTwo.RepRoots
import PhaseTwo.RepPosition
import PhaseTwo.RepGroup
import PhaseTwo.RepLie
import PhaseTwo.RepDensity
import PhaseTwo.RepCoefficient
import PhaseTwo.RepPairing
import PhaseTwo.RepDetected
import PhaseTwo.OrbitOrder
import PhaseTwo.OrbitQuotient
import PhaseTwo.OrbitGraded
import PhaseTwo.OrbitSymbols
import PhaseTwo.OrbitTangent
import PhaseTwo.OrbitMaps
import PhaseTwo.OrbitLift
import PhaseTwo.OrbitFace
import PhaseTwo.OrbitActual
import PhaseTwo.RepConnected
import PhaseTwo.RepStabilizer
import PhaseTwo.RepContraction
import PhaseTwo.RepCentralizer
import PhaseTwo.RepWeyl
import PhaseTwo.RepCascade
import PhaseTwo.RepCascadeImage
import PhaseTwo.RepRankTransport
import PhaseTwo.RepRank
import PhaseTwo.RepArc
import PhaseTwo.RepUniqueness
import PhaseTwo.RepIntegration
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
import PhaseTwo.CAlgebra
import PhaseTwo.COrderRestriction
import PhaseTwo.COrderDegree
import PhaseTwo.COrderAction
import PhaseTwo.COrderNested
import PhaseTwo.COrderNatural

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
#check @PhaseTwo.Orbit.Rows
#print axioms PhaseTwo.Orbit.Rows
#check @PhaseTwo.Orbit.projected_term
#print axioms PhaseTwo.Orbit.projected_term
#check @PhaseTwo.Orbit.rows_of_projection
#print axioms PhaseTwo.Orbit.rows_of_projection
#check @PhaseTwo.Orbit.rows
#print axioms PhaseTwo.Orbit.rows
#check @PhaseTwo.Orbit.Upper
#print axioms PhaseTwo.Orbit.Upper
#check @PhaseTwo.Orbit.upperMap
#print axioms PhaseTwo.Orbit.upperMap
#check @PhaseTwo.Orbit.upperMap_single
#print axioms PhaseTwo.Orbit.upperMap_single
#check @PhaseTwo.Orbit.upperMap_projection
#print axioms PhaseTwo.Orbit.upperMap_projection
#check @PhaseTwo.Orbit.upperMap_detect
#print axioms PhaseTwo.Orbit.upperMap_detect
#check @PhaseTwo.Orbit.upperMap_inj
#print axioms PhaseTwo.Orbit.upperMap_inj
#check @PhaseTwo.Orbit.upperMap_weight
#print axioms PhaseTwo.Orbit.upperMap_weight
#check @PhaseTwo.Orbit.upperMap_surj
#print axioms PhaseTwo.Orbit.upperMap_surj
#check @PhaseTwo.Orbit.upper
#print axioms PhaseTwo.Orbit.upper
#check @PhaseTwo.Orbit.Rows.slot
#print axioms PhaseTwo.Orbit.Rows.slot
#check @PhaseTwo.Orbit.Rows.slot_apply
#print axioms PhaseTwo.Orbit.Rows.slot_apply
#check @PhaseTwo.Orbit.Rows.stage
#print axioms PhaseTwo.Orbit.Rows.stage
#check @PhaseTwo.Orbit.Rows.stable
#print axioms PhaseTwo.Orbit.Rows.stable
#check @PhaseTwo.Orbit.Rows.empty
#print axioms PhaseTwo.Orbit.Rows.empty
#check @PhaseTwo.Orbit.Rows.full
#print axioms PhaseTwo.Orbit.Rows.full
#check @PhaseTwo.Orbit.Rows.entry
#print axioms PhaseTwo.Orbit.Rows.entry
#check @PhaseTwo.Orbit.Rows.entry_surj
#print axioms PhaseTwo.Orbit.Rows.entry_surj
#check @PhaseTwo.Orbit.Rows.step
#print axioms PhaseTwo.Orbit.Rows.step
#check @PhaseTwo.Orbit.Rows.rowChain
#print axioms PhaseTwo.Orbit.Rows.rowChain
#check @PhaseTwo.Orbit.Rows.good
#print axioms PhaseTwo.Orbit.Rows.good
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
#check @PhaseTwo.Orbit.equiv_quotients
#print axioms PhaseTwo.Orbit.equiv_quotients
#check @PhaseTwo.Orbit.equivariant_quotients
#print axioms PhaseTwo.Orbit.equivariant_quotients
#check @PhaseTwo.Orbit.lift_quotients
#print axioms PhaseTwo.Orbit.lift_quotients
#check @PhaseTwo.Orbit.survive_quotients
#print axioms PhaseTwo.Orbit.survive_quotients
#check @PhaseTwo.Orbit.changeGr
#print axioms PhaseTwo.Orbit.changeGr
#check @PhaseTwo.Orbit.changeGr_term
#print axioms PhaseTwo.Orbit.changeGr_term
#check @PhaseTwo.Orbit.gradedQuot
#print axioms PhaseTwo.Orbit.gradedQuot
#check @PhaseTwo.Orbit.gradedQuot_term
#print axioms PhaseTwo.Orbit.gradedQuot_term
#check @PhaseTwo.Orbit.gradedQuot_surj
#print axioms PhaseTwo.Orbit.gradedQuot_surj
#check @PhaseTwo.Orbit.grIncl_squares
#print axioms PhaseTwo.Orbit.grIncl_squares
#check @PhaseTwo.Orbit.LieImage
#print axioms PhaseTwo.Orbit.LieImage
#check @PhaseTwo.Orbit.GroupImage
#print axioms PhaseTwo.Orbit.GroupImage
#check @PhaseTwo.Orbit.tangent
#print axioms PhaseTwo.Orbit.tangent
#check @PhaseTwo.Orbit.atOne
#print axioms PhaseTwo.Orbit.atOne
#check @PhaseTwo.Orbit.tangentQuot
#print axioms PhaseTwo.Orbit.tangentQuot
#check @PhaseTwo.Orbit.tangentQuot_surjective
#print axioms PhaseTwo.Orbit.tangentQuot_surjective
#check @PhaseTwo.Orbit.paired
#print axioms PhaseTwo.Orbit.paired
#check @PhaseTwo.Orbit.onLie
#print axioms PhaseTwo.Orbit.onLie
#check @PhaseTwo.Orbit.paired_onLie
#print axioms PhaseTwo.Orbit.paired_onLie
#check @PhaseTwo.Orbit.onLie_zero
#print axioms PhaseTwo.Orbit.onLie_zero
#check @PhaseTwo.Orbit.grading
#print axioms PhaseTwo.Orbit.grading
#check @PhaseTwo.Orbit.grading_proj
#print axioms PhaseTwo.Orbit.grading_proj
#check @PhaseTwo.Orbit.order_induced
#print axioms PhaseTwo.Orbit.order_induced
#check @PhaseTwo.Orbit.sub_induced
#print axioms PhaseTwo.Orbit.sub_induced
#check @PhaseTwo.Orbit.symbols
#print axioms PhaseTwo.Orbit.symbols
#check @PhaseTwo.Orbit.symbols_term
#print axioms PhaseTwo.Orbit.symbols_term
#check @PhaseTwo.Orbit.embed
#print axioms PhaseTwo.Orbit.embed
#check @PhaseTwo.Orbit.embed_inj
#print axioms PhaseTwo.Orbit.embed_inj
#check @PhaseTwo.Orbit.ambient
#print axioms PhaseTwo.Orbit.ambient
#check @PhaseTwo.Orbit.ambient_eval
#print axioms PhaseTwo.Orbit.ambient_eval
#check @PhaseTwo.Orbit.ambient_square
#print axioms PhaseTwo.Orbit.ambient_square
#check @PhaseTwo.Orbit.ambient_term
#print axioms PhaseTwo.Orbit.ambient_term
#check @PhaseTwo.Orbit.tangentQuot_term
#print axioms PhaseTwo.Orbit.tangentQuot_term
#check @PhaseTwo.Orbit.tangent_commutes
#print axioms PhaseTwo.Orbit.tangent_commutes
#check @PhaseTwo.Orbit.coord_domain
#print axioms PhaseTwo.Orbit.coord_domain
#check @PhaseTwo.Orbit.group_domain
#print axioms PhaseTwo.Orbit.group_domain
#check @PhaseTwo.Orbit.square_symbol_zero
#print axioms PhaseTwo.Orbit.square_symbol_zero
#check @PhaseTwo.Orbit.tangentMap
#print axioms PhaseTwo.Orbit.tangentMap
#check @PhaseTwo.Orbit.tangentMap_quot
#print axioms PhaseTwo.Orbit.tangentMap_quot
#check @PhaseTwo.Orbit.tangentMap_surj
#print axioms PhaseTwo.Orbit.tangentMap_surj
#check @PhaseTwo.Orbit.tangentMap_zero
#print axioms PhaseTwo.Orbit.tangentMap_zero
#check @PhaseTwo.Orbit.tangentMap_ker
#print axioms PhaseTwo.Orbit.tangentMap_ker
#check @PhaseTwo.Orbit.reducedTangent
#print axioms PhaseTwo.Orbit.reducedTangent
#check @PhaseTwo.Orbit.reducedTangent_mk
#print axioms PhaseTwo.Orbit.reducedTangent_mk
#check @PhaseTwo.Orbit.initialMap
#print axioms PhaseTwo.Orbit.initialMap
#check @PhaseTwo.Orbit.initialMap_surj
#print axioms PhaseTwo.Orbit.initialMap_surj
#check @PhaseTwo.Orbit.embedded
#print axioms PhaseTwo.Orbit.embedded
#check @PhaseTwo.Orbit.tangent_order
#print axioms PhaseTwo.Orbit.tangent_order
#check @PhaseTwo.Orbit.lieAct
#print axioms PhaseTwo.Orbit.lieAct
#check @PhaseTwo.Orbit.lieRing
#print axioms PhaseTwo.Orbit.lieRing
#check @PhaseTwo.Orbit.groupRing
#print axioms PhaseTwo.Orbit.groupRing
#check @PhaseTwo.Orbit.cupL
#print axioms PhaseTwo.Orbit.cupL
#check @PhaseTwo.Orbit.cupG
#print axioms PhaseTwo.Orbit.cupG
#check @PhaseTwo.Orbit.cupL_apply
#print axioms PhaseTwo.Orbit.cupL_apply
#check @PhaseTwo.Orbit.cupG_apply
#print axioms PhaseTwo.Orbit.cupG_apply
#check @PhaseTwo.Orbit.cupL_surj
#print axioms PhaseTwo.Orbit.cupL_surj
#check @PhaseTwo.Orbit.cupG_surj
#print axioms PhaseTwo.Orbit.cupG_surj
#check @PhaseTwo.Orbit.cupL_zero
#print axioms PhaseTwo.Orbit.cupL_zero
#check @PhaseTwo.Orbit.cup_ker
#print axioms PhaseTwo.Orbit.cup_ker
#check @PhaseTwo.Orbit.cup_tr
#print axioms PhaseTwo.Orbit.cup_tr
#check @PhaseTwo.Orbit.cupL_equiv
#print axioms PhaseTwo.Orbit.cupL_equiv
#check @PhaseTwo.Orbit.cupG_equiv
#print axioms PhaseTwo.Orbit.cupG_equiv
#check @PhaseTwo.Orbit.paired_invariants
#print axioms PhaseTwo.Orbit.paired_invariants
#check @PhaseTwo.Orbit.lieU
#print axioms PhaseTwo.Orbit.lieU
#check @PhaseTwo.Orbit.groupU
#print axioms PhaseTwo.Orbit.groupU
#check @PhaseTwo.Orbit.lieU_equiv
#print axioms PhaseTwo.Orbit.lieU_equiv
#check @PhaseTwo.Orbit.groupU_equiv
#print axioms PhaseTwo.Orbit.groupU_equiv
#check @PhaseTwo.Orbit.lieU_surj
#print axioms PhaseTwo.Orbit.lieU_surj
#check @PhaseTwo.Orbit.groupU_surj
#print axioms PhaseTwo.Orbit.groupU_surj
#check @PhaseTwo.Orbit.untwist_ker
#print axioms PhaseTwo.Orbit.untwist_ker
#check @PhaseTwo.Orbit.untwist_tr
#print axioms PhaseTwo.Orbit.untwist_tr
#check @PhaseTwo.Orbit.lift_detected
#print axioms PhaseTwo.Orbit.lift_detected
#check @PhaseTwo.Orbit.lift_lie
#print axioms PhaseTwo.Orbit.lift_lie
#check @PhaseTwo.Orbit.lift_group
#print axioms PhaseTwo.Orbit.lift_group
#check @PhaseTwo.Orbit.RegularRing
#print axioms PhaseTwo.Orbit.RegularRing
#check @PhaseTwo.Orbit.FaceConclusion
#print axioms PhaseTwo.Orbit.FaceConclusion
#check @PhaseTwo.Orbit.untwist_regular
#print axioms PhaseTwo.Orbit.untwist_regular
#check @PhaseTwo.Orbit.face_conclusion
#print axioms PhaseTwo.Orbit.face_conclusion
#check @PhaseTwo.Orbit.survives_all
#print axioms PhaseTwo.Orbit.survives_all
#check @PhaseTwo.Orbit.paired_face
#print axioms PhaseTwo.Orbit.paired_face
#check @PhaseTwo.Orbit.image_eq
#print axioms PhaseTwo.Orbit.image_eq
#check @PhaseTwo.Orbit.onLie_surj
#print axioms PhaseTwo.Orbit.onLie_surj
#check @PhaseTwo.Orbit.tangent_embed
#print axioms PhaseTwo.Orbit.tangent_embed
#check @PhaseTwo.Orbit.tangent_embed_inj
#print axioms PhaseTwo.Orbit.tangent_embed_inj
#check @PhaseTwo.Orbit.tangent_embed_range
#print axioms PhaseTwo.Orbit.tangent_embed_range
#check @PhaseTwo.Orbit.lieEvaluation
#print axioms PhaseTwo.Orbit.lieEvaluation
#check @PhaseTwo.Orbit.lieEvaluation_val
#print axioms PhaseTwo.Orbit.lieEvaluation_val
#check @PhaseTwo.Orbit.orderAtOne
#print axioms PhaseTwo.Orbit.orderAtOne
#check @PhaseTwo.Orbit.symbols_exist
#print axioms PhaseTwo.Orbit.symbols_exist
#check @PhaseTwo.Orbit.actualSymbols
#print axioms PhaseTwo.Orbit.actualSymbols
#check @PhaseTwo.Orbit.actualSymbols_val
#print axioms PhaseTwo.Orbit.actualSymbols_val
#check @PhaseTwo.Orbit.ambient_any
#print axioms PhaseTwo.Orbit.ambient_any
#check @PhaseTwo.Orbit.fromTate
#print axioms PhaseTwo.Orbit.fromTate
#check @PhaseTwo.Orbit.tate_filtered
#print axioms PhaseTwo.Orbit.tate_filtered
#check @PhaseTwo.Orbit.order_is_image
#print axioms PhaseTwo.Orbit.order_is_image
#check @PhaseTwo.Orbit.actualSymbols_term
#print axioms PhaseTwo.Orbit.actualSymbols_term
#check @PhaseTwo.Orbit.actualSymbols_lift
#print axioms PhaseTwo.Orbit.actualSymbols_lift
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
#check @PhaseTwo.Rep.flow_connected
#print axioms PhaseTwo.Rep.flow_connected
#check @PhaseTwo.Rep.face_centralizes
#print axioms PhaseTwo.Rep.face_centralizes
#check @PhaseTwo.Rep.face_contracts
#print axioms PhaseTwo.Rep.face_contracts
#check @PhaseTwo.Rep.unipotent_in_component
#print axioms PhaseTwo.Rep.unipotent_in_component
#check @PhaseTwo.Rep.borel_centralizer_connected
#print axioms PhaseTwo.Rep.borel_centralizer_connected
#check @PhaseTwo.Rep.open_centralizer_connected
#print axioms PhaseTwo.Rep.open_centralizer_connected
#check @PhaseTwo.Rep.conjugate_centralizer_connected
#print axioms PhaseTwo.Rep.conjugate_centralizer_connected
#check @PhaseTwo.Rep.centralizer_connected
#print axioms PhaseTwo.Rep.centralizer_connected
#check @PhaseTwo.Rep.involution_stabilizer_connected
#print axioms PhaseTwo.Rep.involution_stabilizer_connected
#check @PhaseTwo.Rep.cone_stabilizer_connected
#print axioms PhaseTwo.Rep.cone_stabilizer_connected
#check @PhaseTwo.Rep.involution_stabilizer_prime
#print axioms PhaseTwo.Rep.involution_stabilizer_prime
#check @PhaseTwo.Rep.cone_stabilizer_prime
#print axioms PhaseTwo.Rep.cone_stabilizer_prime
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
#check @PhaseTwo.Orbit.reduced_stabilizers
#print axioms PhaseTwo.Orbit.reduced_stabilizers
#check @PhaseTwo.Orbit.RestrictedSplitting
#print axioms PhaseTwo.Orbit.RestrictedSplitting
#check @PhaseTwo.Orbit.unique_restriction
#print axioms PhaseTwo.Orbit.unique_restriction
#check @PhaseTwo.Orbit.PairedAlgebras
#print axioms PhaseTwo.Orbit.PairedAlgebras
#check @PhaseTwo.Orbit.theoremC_orbit
#print axioms PhaseTwo.Orbit.theoremC_orbit
#check @PhaseTwo.Orbit.onLieRing
#print axioms PhaseTwo.Orbit.onLieRing
#check @PhaseTwo.Orbit.onGroupRing
#print axioms PhaseTwo.Orbit.onGroupRing
#check @PhaseTwo.Orbit.fromExt
#print axioms PhaseTwo.Orbit.fromExt
#check @PhaseTwo.Orbit.fromExt_bar
#print axioms PhaseTwo.Orbit.fromExt_bar
#check @PhaseTwo.Orbit.fromExt_val
#print axioms PhaseTwo.Orbit.fromExt_val
#check @PhaseTwo.Orbit.fromExt_surj
#print axioms PhaseTwo.Orbit.fromExt_surj
#check @PhaseTwo.Orbit.fromTate_surj
#print axioms PhaseTwo.Orbit.fromTate_surj
#check @PhaseTwo.Orbit.fromExt_rational
#print axioms PhaseTwo.Orbit.fromExt_rational
#check @PhaseTwo.Orbit.fromTate_rational
#print axioms PhaseTwo.Orbit.fromTate_rational
#check @PhaseTwo.Orbit.RestrictedSplitting.ext_square
#print axioms PhaseTwo.Orbit.RestrictedSplitting.ext_square
#check @PhaseTwo.Orbit.fromGr
#print axioms PhaseTwo.Orbit.fromGr
#check @PhaseTwo.Orbit.fromGr_term
#print axioms PhaseTwo.Orbit.fromGr_term
#check @PhaseTwo.Orbit.fromGr_square
#print axioms PhaseTwo.Orbit.fromGr_square
#check @PhaseTwo.Orbit.fromGr_surj
#print axioms PhaseTwo.Orbit.fromGr_surj
#check @PhaseTwo.Orbit.polynomial
#print axioms PhaseTwo.Orbit.polynomial
#check @PhaseTwo.Orbit.polynomial_iff
#print axioms PhaseTwo.Orbit.polynomial_iff
#check @PhaseTwo.Orbit.polynomial_lift
#print axioms PhaseTwo.Orbit.polynomial_lift
#check @PhaseTwo.Orbit.fromGr_strict
#print axioms PhaseTwo.Orbit.fromGr_strict
#check @PhaseTwo.Orbit.actualSymbols_degree
#print axioms PhaseTwo.Orbit.actualSymbols_degree
#check @PhaseTwo.Orbit.RestrictedSplitting.term
#print axioms PhaseTwo.Orbit.RestrictedSplitting.term
#check @PhaseTwo.Orbit.order_stable
#print axioms PhaseTwo.Orbit.order_stable
#check @PhaseTwo.Orbit.InducedOrder
#print axioms PhaseTwo.Orbit.InducedOrder
#check @PhaseTwo.Orbit.InducedOrder.unique
#print axioms PhaseTwo.Orbit.InducedOrder.unique
#check @PhaseTwo.Orbit.order_intertwines
#print axioms PhaseTwo.Orbit.order_intertwines
#check @PhaseTwo.Orbit.order_action
#print axioms PhaseTwo.Orbit.order_action
#check @PhaseTwo.Orbit.quotient_equivariant
#print axioms PhaseTwo.Orbit.quotient_equivariant
#check @PhaseTwo.Orbit.lieQuotient
#print axioms PhaseTwo.Orbit.lieQuotient
#check @PhaseTwo.Orbit.groupQuotient
#print axioms PhaseTwo.Orbit.groupQuotient
#check @PhaseTwo.Orbit.lieQuotient_rational
#print axioms PhaseTwo.Orbit.lieQuotient_rational
#check @PhaseTwo.Orbit.groupQuotient_rational
#print axioms PhaseTwo.Orbit.groupQuotient_rational
#check @PhaseTwo.Orbit.lieRestriction
#print axioms PhaseTwo.Orbit.lieRestriction
#check @PhaseTwo.Orbit.groupRestriction
#print axioms PhaseTwo.Orbit.groupRestriction
#check @PhaseTwo.Orbit.lieRestriction_ext
#print axioms PhaseTwo.Orbit.lieRestriction_ext
#check @PhaseTwo.Orbit.groupRestriction_tate
#print axioms PhaseTwo.Orbit.groupRestriction_tate
#check @PhaseTwo.Orbit.lieRestriction_rational
#print axioms PhaseTwo.Orbit.lieRestriction_rational
#check @PhaseTwo.Orbit.groupRestriction_rational
#print axioms PhaseTwo.Orbit.groupRestriction_rational
#check @PhaseTwo.Orbit.lieRestriction_strict
#print axioms PhaseTwo.Orbit.lieRestriction_strict
#check @PhaseTwo.Orbit.groupRestriction_strict
#print axioms PhaseTwo.Orbit.groupRestriction_strict
#check @PhaseTwo.Orbit.grRestriction
#print axioms PhaseTwo.Orbit.grRestriction
#check @PhaseTwo.Orbit.grRestriction_term
#print axioms PhaseTwo.Orbit.grRestriction_term
#check @PhaseTwo.Orbit.grRestriction_gr
#print axioms PhaseTwo.Orbit.grRestriction_gr
#check @PhaseTwo.Orbit.grRestriction_rational
#print axioms PhaseTwo.Orbit.grRestriction_rational
#check @PhaseTwo.Orbit.actualSymbols_natural
#print axioms PhaseTwo.Orbit.actualSymbols_natural
#check @PhaseTwo.Orbit.RestrictedSplitting.natural
#print axioms PhaseTwo.Orbit.RestrictedSplitting.natural
#check @PhaseTwo.Orbit.restrictions_surjective
#print axioms PhaseTwo.Orbit.restrictions_surjective
#check @PhaseTwo.Orbit.restrictions_trans
#print axioms PhaseTwo.Orbit.restrictions_trans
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
