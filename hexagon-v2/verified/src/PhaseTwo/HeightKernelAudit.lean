import PhaseTwo.HeightKernelCoefficient
import PhaseTwo.HeightKernelRelative
import PhaseTwo.HeightKernelLower
import PhaseTwo.HeightKernelReduction
import PhaseTwo.HeightKernelStage
import PhaseTwo.HeightKernelStrict
import PhaseTwo.HeightKernelUntwist
import PhaseTwo.HeightKernelSpace
import PhaseTwo.HeightKernelClosed
import PhaseTwo.HeightKernelScalar
import PhaseTwo.HeightKernelBase
import PhaseTwo.HeightKernelRings
import PhaseTwo.HeightKernelField
import PhaseTwo.HeightKernelGeometric
import PhaseTwo.HeightKernelCut
import PhaseTwo.HeightKernelLayer
import PhaseTwo.HeightKernelImage
import PhaseTwo.HeightKernelPure
import PhaseTwo.HeightKernelFiltration
import PhaseTwo.HeightKernelTransport
import PhaseTwo.HeightKernelAscent
import PhaseTwo.HeightKernelQuotient
import PhaseTwo.HeightKernelPieceScalar
import PhaseTwo.HeightKernelPieceExact
import PhaseTwo.HeightKernelPair
import PhaseTwo.HeightKernelSystem
import PhaseTwo.HeightKernelLevi
import PhaseTwo.HeightKernelLayerScalar
import PhaseTwo.HeightKernelExact
import PhaseTwo.HeightKernelRestriction
import PhaseTwo.HeightKernelTop
import PhaseTwo.HeightKernelCount
import PhaseTwo.HeightKernelDifference
import PhaseTwo.HeightKernelEmbedding
import PhaseTwo.HeightKernelLabel
import PhaseTwo.HeightKernelDegree
import PhaseTwo.HeightKernelDegreeLevi
import PhaseTwo.HeightKernelBigraded
import PhaseTwo.HeightKernelForms
import PhaseTwo.HeightKernelJoint
import PhaseTwo.HeightKernelJointExact
import PhaseTwo.HeightKernelAmbient
import PhaseTwo.HeightKernelDegreeKernel
import PhaseTwo.HeightKernelDegreeBar
import PhaseTwo.HeightKernelJointClosed
import PhaseTwo.HeightKernelJointGood
import PhaseTwo.HeightKernelWitness
import PhaseTwo.HeightKernelSupport
import PhaseTwo.HeightKernelRank
import PhaseTwo.HeightKernelRankStage
import PhaseTwo.HeightKernelRankField
import PhaseTwo.HeightKernelRankJoint
import PhaseTwo.HeightKernelRankLayer
import PhaseTwo.HeightKernelCounted
import PhaseTwo.HeightKernelLabels

open PhaseTwo.HeightKernel

#check @PhaseTwo.HeightKernel.coefficient
#print axioms PhaseTwo.HeightKernel.coefficient
#check @PhaseTwo.HeightKernel.high_weight_zero
#print axioms PhaseTwo.HeightKernel.high_weight_zero
#check @PhaseTwo.HeightKernel.Relative
#print axioms PhaseTwo.HeightKernel.Relative
#check @PhaseTwo.HeightKernel.relative_zero
#print axioms PhaseTwo.HeightKernel.relative_zero
#check @PhaseTwo.HeightKernel.Relative.of_le
#print axioms PhaseTwo.HeightKernel.Relative.of_le
#check @PhaseTwo.HeightKernel.Relative.sub
#print axioms PhaseTwo.HeightKernel.Relative.sub
#check @PhaseTwo.HeightKernel.relative_mem
#print axioms PhaseTwo.HeightKernel.relative_mem
#check @PhaseTwo.HeightKernel.change_bound
#print axioms PhaseTwo.HeightKernel.change_bound
#check @PhaseTwo.HeightKernel.section_relative
#print axioms PhaseTwo.HeightKernel.section_relative
#check @PhaseTwo.HeightKernel.coefficient_kernel
#print axioms PhaseTwo.HeightKernel.coefficient_kernel
#check @PhaseTwo.HeightKernel.matrix_mem
#print axioms PhaseTwo.HeightKernel.matrix_mem
#check @PhaseTwo.HeightKernel.matrix_lift
#print axioms PhaseTwo.HeightKernel.matrix_lift
#check @PhaseTwo.HeightKernel.reduce_one
#print axioms PhaseTwo.HeightKernel.reduce_one
#check @PhaseTwo.HeightKernel.reduce_link
#print axioms PhaseTwo.HeightKernel.reduce_link
#check @PhaseTwo.HeightKernel.reduce_series
#print axioms PhaseTwo.HeightKernel.reduce_series
#check @PhaseTwo.HeightKernel.finite_orbit
#print axioms PhaseTwo.HeightKernel.finite_orbit
#check @PhaseTwo.HeightKernel.finite_stage
#print axioms PhaseTwo.HeightKernel.finite_stage
#check @PhaseTwo.HeightKernel.reduce
#print axioms PhaseTwo.HeightKernel.reduce
#check @PhaseTwo.HeightKernel.strict
#print axioms PhaseTwo.HeightKernel.strict
#check @PhaseTwo.HeightKernel.strict_surjective
#print axioms PhaseTwo.HeightKernel.strict_surjective
#check @PhaseTwo.HeightKernel.along_factor
#print axioms PhaseTwo.HeightKernel.along_factor
#check @PhaseTwo.HeightKernel.along_act
#print axioms PhaseTwo.HeightKernel.along_act
#check @PhaseTwo.HeightKernel.untwist_along
#print axioms PhaseTwo.HeightKernel.untwist_along
#check @PhaseTwo.HeightKernel.height_along
#print axioms PhaseTwo.HeightKernel.height_along
#check @PhaseTwo.HeightKernel.stage
#print axioms PhaseTwo.HeightKernel.stage
#check @PhaseTwo.HeightKernel.stage_mono
#print axioms PhaseTwo.HeightKernel.stage_mono
#check @PhaseTwo.HeightKernel.exhaustive
#print axioms PhaseTwo.HeightKernel.exhaustive
#check @PhaseTwo.HeightKernel.stage_stable
#print axioms PhaseTwo.HeightKernel.stage_stable
#check @PhaseTwo.HeightKernel.untwist_stage
#print axioms PhaseTwo.HeightKernel.untwist_stage
#check @PhaseTwo.HeightKernel.untwist_image
#print axioms PhaseTwo.HeightKernel.untwist_image
#check @PhaseTwo.HeightKernel.rational_strict
#print axioms PhaseTwo.HeightKernel.rational_strict
#check @PhaseTwo.HeightKernel.closed_strict
#print axioms PhaseTwo.HeightKernel.closed_strict
#check @PhaseTwo.HeightKernel.closed_ext
#print axioms PhaseTwo.HeightKernel.closed_ext
#check @PhaseTwo.HeightKernel.closed_tate
#print axioms PhaseTwo.HeightKernel.closed_tate
#check @PhaseTwo.HeightKernel.extend_inter
#print axioms PhaseTwo.HeightKernel.extend_inter
#check @PhaseTwo.HeightKernel.extend_image
#print axioms PhaseTwo.HeightKernel.extend_image
#check @PhaseTwo.HeightKernel.extend_kernel
#print axioms PhaseTwo.HeightKernel.extend_kernel
#check @PhaseTwo.HeightKernel.along_scalar
#print axioms PhaseTwo.HeightKernel.along_scalar
#check @PhaseTwo.HeightKernel.stage_scalar
#print axioms PhaseTwo.HeightKernel.stage_scalar
#check @PhaseTwo.HeightKernel.stage_part
#print axioms PhaseTwo.HeightKernel.stage_part
#check @PhaseTwo.HeightKernel.stage_original
#print axioms PhaseTwo.HeightKernel.stage_original
#check @PhaseTwo.HeightKernel.stageEquiv
#print axioms PhaseTwo.HeightKernel.stageEquiv
#check @PhaseTwo.HeightKernel.stageEquiv_tmul
#print axioms PhaseTwo.HeightKernel.stageEquiv_tmul
#check @PhaseTwo.HeightKernel.strict_iff
#print axioms PhaseTwo.HeightKernel.strict_iff
#check @PhaseTwo.HeightKernel.extStage
#print axioms PhaseTwo.HeightKernel.extStage
#check @PhaseTwo.HeightKernel.tateStage
#print axioms PhaseTwo.HeightKernel.tateStage
#check @PhaseTwo.HeightKernel.ext_stable
#print axioms PhaseTwo.HeightKernel.ext_stable
#check @PhaseTwo.HeightKernel.tate_stable
#print axioms PhaseTwo.HeightKernel.tate_stable
#check @PhaseTwo.HeightKernel.ext_scalar
#print axioms PhaseTwo.HeightKernel.ext_scalar
#check @PhaseTwo.HeightKernel.tate_scalar
#print axioms PhaseTwo.HeightKernel.tate_scalar
#check @PhaseTwo.HeightKernel.extEquiv
#print axioms PhaseTwo.HeightKernel.extEquiv
#check @PhaseTwo.HeightKernel.tateEquiv
#print axioms PhaseTwo.HeightKernel.tateEquiv
#check @PhaseTwo.HeightKernel.extEquiv_tmul
#print axioms PhaseTwo.HeightKernel.extEquiv_tmul
#check @PhaseTwo.HeightKernel.tateEquiv_tmul
#print axioms PhaseTwo.HeightKernel.tateEquiv_tmul
#check @PhaseTwo.HeightKernel.ext_strict_iff
#print axioms PhaseTwo.HeightKernel.ext_strict_iff
#check @PhaseTwo.HeightKernel.tate_strict_iff
#print axioms PhaseTwo.HeightKernel.tate_strict_iff
#check @PhaseTwo.HeightKernel.strict_field
#print axioms PhaseTwo.HeightKernel.strict_field
#check @PhaseTwo.HeightKernel.ext_geometric
#print axioms PhaseTwo.HeightKernel.ext_geometric
#check @PhaseTwo.HeightKernel.tate_geometric
#print axioms PhaseTwo.HeightKernel.tate_geometric
#check @PhaseTwo.HeightKernel.section_lift
#print axioms PhaseTwo.HeightKernel.section_lift
#check @PhaseTwo.HeightKernel.section_zero
#print axioms PhaseTwo.HeightKernel.section_zero
#check @PhaseTwo.HeightKernel.link_cut
#print axioms PhaseTwo.HeightKernel.link_cut
#check @PhaseTwo.HeightKernel.cut
#print axioms PhaseTwo.HeightKernel.cut
#check @PhaseTwo.HeightKernel.Layer
#print axioms PhaseTwo.HeightKernel.Layer
#check @PhaseTwo.HeightKernel.LayerMap
#print axioms PhaseTwo.HeightKernel.LayerMap
#check @PhaseTwo.HeightKernel.IsLayer
#print axioms PhaseTwo.HeightKernel.IsLayer
#check @PhaseTwo.HeightKernel.layer_exists
#print axioms PhaseTwo.HeightKernel.layer_exists
#check @PhaseTwo.HeightKernel.LayerMap.image
#print axioms PhaseTwo.HeightKernel.LayerMap.image
#check @PhaseTwo.HeightKernel.LayerMap.le
#print axioms PhaseTwo.HeightKernel.LayerMap.le
#check @PhaseTwo.HeightKernel.LayerMap.stable
#print axioms PhaseTwo.HeightKernel.LayerMap.stable
#check @PhaseTwo.HeightKernel.LayerMap.project
#print axioms PhaseTwo.HeightKernel.LayerMap.project
#check @PhaseTwo.HeightKernel.LayerMap.project_onto
#print axioms PhaseTwo.HeightKernel.LayerMap.project_onto
#check @PhaseTwo.HeightKernel.LayerMap.keep
#print axioms PhaseTwo.HeightKernel.LayerMap.keep
#check @PhaseTwo.HeightKernel.Pure
#print axioms PhaseTwo.HeightKernel.Pure
#check @PhaseTwo.HeightKernel.LayerMap.pure_step
#print axioms PhaseTwo.HeightKernel.LayerMap.pure_step
#check @PhaseTwo.HeightKernel.LayerMap.steps
#print axioms PhaseTwo.HeightKernel.LayerMap.steps
#check @PhaseTwo.HeightKernel.LayerMap.filtration
#print axioms PhaseTwo.HeightKernel.LayerMap.filtration
#check @PhaseTwo.HeightKernel.PureRational
#print axioms PhaseTwo.HeightKernel.PureRational
#check @PhaseTwo.HeightKernel.rational_pure
#print axioms PhaseTwo.HeightKernel.rational_pure
#check @PhaseTwo.HeightKernel.strict_pure
#print axioms PhaseTwo.HeightKernel.strict_pure
#check @PhaseTwo.HeightKernel.layer_good
#print axioms PhaseTwo.HeightKernel.layer_good
#check @PhaseTwo.HeightKernel.level_good
#print axioms PhaseTwo.HeightKernel.level_good
#check @PhaseTwo.HeightKernel.levi_transport
#print axioms PhaseTwo.HeightKernel.levi_transport
#check @PhaseTwo.HeightKernel.levi_ascent
#print axioms PhaseTwo.HeightKernel.levi_ascent
#check @PhaseTwo.HeightKernel.levi_geometric
#print axioms PhaseTwo.HeightKernel.levi_geometric
#check @PhaseTwo.HeightKernel.levi_tower
#print axioms PhaseTwo.HeightKernel.levi_tower
#check @PhaseTwo.HeightKernel.Piece
#print axioms PhaseTwo.HeightKernel.Piece
#check @PhaseTwo.HeightKernel.project
#print axioms PhaseTwo.HeightKernel.project
#check @PhaseTwo.HeightKernel.project_onto
#print axioms PhaseTwo.HeightKernel.project_onto
#check @PhaseTwo.HeightKernel.project_zero
#print axioms PhaseTwo.HeightKernel.project_zero
#check @PhaseTwo.HeightKernel.project_exact
#print axioms PhaseTwo.HeightKernel.project_exact
#check @PhaseTwo.HeightKernel.quotient_equiv
#print axioms PhaseTwo.HeightKernel.quotient_equiv
#check @PhaseTwo.HeightKernel.piece_untwist
#print axioms PhaseTwo.HeightKernel.piece_untwist
#check @PhaseTwo.HeightKernel.piece_inclusion
#print axioms PhaseTwo.HeightKernel.piece_inclusion
#check @PhaseTwo.HeightKernel.piece_scalar
#print axioms PhaseTwo.HeightKernel.piece_scalar
#check @PhaseTwo.HeightKernel.pieceMap
#print axioms PhaseTwo.HeightKernel.pieceMap
#check @PhaseTwo.HeightKernel.pieceMap_project
#print axioms PhaseTwo.HeightKernel.pieceMap_project
#check @PhaseTwo.HeightKernel.pieceIn
#print axioms PhaseTwo.HeightKernel.pieceIn
#check @PhaseTwo.HeightKernel.pieceIn_project
#print axioms PhaseTwo.HeightKernel.pieceIn_project
#check @PhaseTwo.HeightKernel.pieceIn_injective
#print axioms PhaseTwo.HeightKernel.pieceIn_injective
#check @PhaseTwo.HeightKernel.pieceOut
#print axioms PhaseTwo.HeightKernel.pieceOut
#check @PhaseTwo.HeightKernel.pieceOut_project
#print axioms PhaseTwo.HeightKernel.pieceOut_project
#check @PhaseTwo.HeightKernel.pieceOut_onto
#print axioms PhaseTwo.HeightKernel.pieceOut_onto
#check @PhaseTwo.HeightKernel.piece_exact
#print axioms PhaseTwo.HeightKernel.piece_exact
#check @PhaseTwo.HeightKernel.piece_exact_test
#print axioms PhaseTwo.HeightKernel.piece_exact_test
#check @PhaseTwo.HeightKernel.Pair
#print axioms PhaseTwo.HeightKernel.Pair
#check @PhaseTwo.HeightKernel.pair_exists
#print axioms PhaseTwo.HeightKernel.pair_exists
#check @PhaseTwo.HeightKernel.Pair.act_level
#print axioms PhaseTwo.HeightKernel.Pair.act_level
#check @PhaseTwo.HeightKernel.Pair.act_project
#print axioms PhaseTwo.HeightKernel.Pair.act_project
#check @PhaseTwo.HeightKernel.Pair.natural
#print axioms PhaseTwo.HeightKernel.Pair.natural
#check @PhaseTwo.HeightKernel.Pair.natural_level
#print axioms PhaseTwo.HeightKernel.Pair.natural_level
#check @PhaseTwo.HeightKernel.GoodAt
#print axioms PhaseTwo.HeightKernel.GoodAt
#check @PhaseTwo.HeightKernel.at_level
#print axioms PhaseTwo.HeightKernel.at_level
#check @PhaseTwo.HeightKernel.at_restriction
#print axioms PhaseTwo.HeightKernel.at_restriction
#check @PhaseTwo.HeightKernel.ext_good
#print axioms PhaseTwo.HeightKernel.ext_good
#check @PhaseTwo.HeightKernel.tate_good
#print axioms PhaseTwo.HeightKernel.tate_good
#check @PhaseTwo.HeightKernel.piece_scalar_twist
#print axioms PhaseTwo.HeightKernel.piece_scalar_twist
#check @PhaseTwo.HeightKernel.extLayer
#print axioms PhaseTwo.HeightKernel.extLayer
#check @PhaseTwo.HeightKernel.ext_layer_scalar
#print axioms PhaseTwo.HeightKernel.ext_layer_scalar
#check @PhaseTwo.HeightKernel.ext_layer_untwist
#print axioms PhaseTwo.HeightKernel.ext_layer_untwist
#check @PhaseTwo.HeightKernel.tateLayer
#print axioms PhaseTwo.HeightKernel.tateLayer
#check @PhaseTwo.HeightKernel.tate_layer_scalar
#print axioms PhaseTwo.HeightKernel.tate_layer_scalar
#check @PhaseTwo.HeightKernel.tate_layer_untwist
#print axioms PhaseTwo.HeightKernel.tate_layer_untwist
#check @PhaseTwo.HeightKernel.UniversalExact
#print axioms PhaseTwo.HeightKernel.UniversalExact
#check @PhaseTwo.HeightKernel.universal_exact
#print axioms PhaseTwo.HeightKernel.universal_exact
#check @PhaseTwo.HeightKernel.levelOut
#print axioms PhaseTwo.HeightKernel.levelOut
#check @PhaseTwo.HeightKernel.levelIn
#print axioms PhaseTwo.HeightKernel.levelIn
#check @PhaseTwo.HeightKernel.levelOut_onto
#print axioms PhaseTwo.HeightKernel.levelOut_onto
#check @PhaseTwo.HeightKernel.level_exact
#print axioms PhaseTwo.HeightKernel.level_exact
#check @PhaseTwo.HeightKernel.ExactLayers
#print axioms PhaseTwo.HeightKernel.ExactLayers
#check @PhaseTwo.HeightKernel.exact_layers
#print axioms PhaseTwo.HeightKernel.exact_layers
#check @PhaseTwo.HeightKernel.restriction_layers
#print axioms PhaseTwo.HeightKernel.restriction_layers
#check @PhaseTwo.HeightKernel.ext_exact
#print axioms PhaseTwo.HeightKernel.ext_exact
#check @PhaseTwo.HeightKernel.tate_exact
#print axioms PhaseTwo.HeightKernel.tate_exact
#check @PhaseTwo.HeightKernel.topWeight
#print axioms PhaseTwo.HeightKernel.topWeight
#check @PhaseTwo.HeightKernel.multiplicity
#print axioms PhaseTwo.HeightKernel.multiplicity
#check @PhaseTwo.HeightKernel.topWeight_le
#print axioms PhaseTwo.HeightKernel.topWeight_le
#check @PhaseTwo.HeightKernel.topWeight_sub
#print axioms PhaseTwo.HeightKernel.topWeight_sub
#check @PhaseTwo.HeightKernel.topWeight_finite
#print axioms PhaseTwo.HeightKernel.topWeight_finite
#check @PhaseTwo.HeightKernel.eval_zero
#print axioms PhaseTwo.HeightKernel.eval_zero
#check @PhaseTwo.HeightKernel.topWeight_other
#print axioms PhaseTwo.HeightKernel.topWeight_other
#check @PhaseTwo.HeightKernel.evaluation
#print axioms PhaseTwo.HeightKernel.evaluation
#check @PhaseTwo.HeightKernel.evaluation_ker
#print axioms PhaseTwo.HeightKernel.evaluation_ker
#check @PhaseTwo.HeightKernel.evaluation_onto
#print axioms PhaseTwo.HeightKernel.evaluation_onto
#check @PhaseTwo.HeightKernel.rank_short
#print axioms PhaseTwo.HeightKernel.rank_short
#check @PhaseTwo.HeightKernel.count_section
#print axioms PhaseTwo.HeightKernel.count_section
#check @PhaseTwo.HeightKernel.HasFactor
#print axioms PhaseTwo.HeightKernel.HasFactor
#check @PhaseTwo.HeightKernel.count_link
#print axioms PhaseTwo.HeightKernel.count_link
#check @PhaseTwo.HeightKernel.factorCount
#print axioms PhaseTwo.HeightKernel.factorCount
#check @PhaseTwo.HeightKernel.factorCount_succ
#print axioms PhaseTwo.HeightKernel.factorCount_succ
#check @PhaseTwo.HeightKernel.count_prefix
#print axioms PhaseTwo.HeightKernel.count_prefix
#check @PhaseTwo.HeightKernel.count_factors
#print axioms PhaseTwo.HeightKernel.count_factors
#check @PhaseTwo.HeightKernel.weight_map
#print axioms PhaseTwo.HeightKernel.weight_map
#check @PhaseTwo.HeightKernel.reflect_level
#print axioms PhaseTwo.HeightKernel.reflect_level
#check @PhaseTwo.HeightKernel.topWeight_map
#print axioms PhaseTwo.HeightKernel.topWeight_map
#check @PhaseTwo.HeightKernel.multiplicity_add
#print axioms PhaseTwo.HeightKernel.multiplicity_add
#check @PhaseTwo.HeightKernel.count_difference
#print axioms PhaseTwo.HeightKernel.count_difference
#check @PhaseTwo.HeightKernel.reflect_weight
#print axioms PhaseTwo.HeightKernel.reflect_weight
#check @PhaseTwo.HeightKernel.topWeight_image
#print axioms PhaseTwo.HeightKernel.topWeight_image
#check @PhaseTwo.HeightKernel.multiplicity_image
#print axioms PhaseTwo.HeightKernel.multiplicity_image
#check @PhaseTwo.HeightKernel.multiplicity_subtype
#print axioms PhaseTwo.HeightKernel.multiplicity_subtype
#check @PhaseTwo.HeightKernel.highest_of_top
#print axioms PhaseTwo.HeightKernel.highest_of_top
#check @PhaseTwo.HeightKernel.projector_highest
#print axioms PhaseTwo.HeightKernel.projector_highest
#check @PhaseTwo.HeightKernel.highest_homogeneous
#print axioms PhaseTwo.HeightKernel.highest_homogeneous
#check @PhaseTwo.HeightKernel.upper_line
#print axioms PhaseTwo.HeightKernel.upper_line
#check @PhaseTwo.HeightKernel.target_line
#print axioms PhaseTwo.HeightKernel.target_line
#check @PhaseTwo.HeightKernel.targetCount
#print axioms PhaseTwo.HeightKernel.targetCount
#check @PhaseTwo.HeightKernel.target_count
#print axioms PhaseTwo.HeightKernel.target_count
#check @PhaseTwo.HeightKernel.DegreeRestriction
#print axioms PhaseTwo.HeightKernel.DegreeRestriction
#check @PhaseTwo.HeightKernel.degree_restriction
#print axioms PhaseTwo.HeightKernel.degree_restriction
#check @PhaseTwo.HeightKernel.sourceCount
#print axioms PhaseTwo.HeightKernel.sourceCount
#check @PhaseTwo.HeightKernel.kernelCount
#print axioms PhaseTwo.HeightKernel.kernelCount
#check @PhaseTwo.HeightKernel.move_action
#print axioms PhaseTwo.HeightKernel.move_action
#check @PhaseTwo.HeightKernel.tate_source
#print axioms PhaseTwo.HeightKernel.tate_source
#check @PhaseTwo.HeightKernel.tate_target
#print axioms PhaseTwo.HeightKernel.tate_target
#check @PhaseTwo.HeightKernel.ext_degree
#print axioms PhaseTwo.HeightKernel.ext_degree
#check @PhaseTwo.HeightKernel.tate_degree
#print axioms PhaseTwo.HeightKernel.tate_degree
#check @PhaseTwo.HeightKernel.extPart
#print axioms PhaseTwo.HeightKernel.extPart
#check @PhaseTwo.HeightKernel.barPart
#print axioms PhaseTwo.HeightKernel.barPart
#check @PhaseTwo.HeightKernel.tatePart
#print axioms PhaseTwo.HeightKernel.tatePart
#check @PhaseTwo.HeightKernel.intertwines_along
#print axioms PhaseTwo.HeightKernel.intertwines_along
#check @PhaseTwo.HeightKernel.degree_height
#print axioms PhaseTwo.HeightKernel.degree_height
#check @PhaseTwo.HeightKernel.extPart_stable
#print axioms PhaseTwo.HeightKernel.extPart_stable
#check @PhaseTwo.HeightKernel.extPart_strict
#print axioms PhaseTwo.HeightKernel.extPart_strict
#check @PhaseTwo.HeightKernel.level_iso
#print axioms PhaseTwo.HeightKernel.level_iso
#check @PhaseTwo.HeightKernel.split_part
#print axioms PhaseTwo.HeightKernel.split_part
#check @PhaseTwo.HeightKernel.bar_part
#print axioms PhaseTwo.HeightKernel.bar_part
#check @PhaseTwo.HeightKernel.split_target
#print axioms PhaseTwo.HeightKernel.split_target
#check @PhaseTwo.HeightKernel.bar_target
#print axioms PhaseTwo.HeightKernel.bar_target
#check @PhaseTwo.HeightKernel.tatePart_strict
#print axioms PhaseTwo.HeightKernel.tatePart_strict
#check @PhaseTwo.HeightKernel.barPart_strict
#print axioms PhaseTwo.HeightKernel.barPart_strict
#check @PhaseTwo.HeightKernel.extend_tatePiece
#print axioms PhaseTwo.HeightKernel.extend_tatePiece
#check @PhaseTwo.HeightKernel.extJoint
#print axioms PhaseTwo.HeightKernel.extJoint
#check @PhaseTwo.HeightKernel.extPart_scalar
#print axioms PhaseTwo.HeightKernel.extPart_scalar
#check @PhaseTwo.HeightKernel.extJoint_scalar
#print axioms PhaseTwo.HeightKernel.extJoint_scalar
#check @PhaseTwo.HeightKernel.extJoint_equiv
#print axioms PhaseTwo.HeightKernel.extJoint_equiv
#check @PhaseTwo.HeightKernel.barJoint
#print axioms PhaseTwo.HeightKernel.barJoint
#check @PhaseTwo.HeightKernel.barPart_scalar
#print axioms PhaseTwo.HeightKernel.barPart_scalar
#check @PhaseTwo.HeightKernel.barJoint_scalar
#print axioms PhaseTwo.HeightKernel.barJoint_scalar
#check @PhaseTwo.HeightKernel.barJoint_equiv
#print axioms PhaseTwo.HeightKernel.barJoint_equiv
#check @PhaseTwo.HeightKernel.tateJoint
#print axioms PhaseTwo.HeightKernel.tateJoint
#check @PhaseTwo.HeightKernel.tatePart_scalar
#print axioms PhaseTwo.HeightKernel.tatePart_scalar
#check @PhaseTwo.HeightKernel.tateJoint_scalar
#print axioms PhaseTwo.HeightKernel.tateJoint_scalar
#check @PhaseTwo.HeightKernel.tateJoint_equiv
#print axioms PhaseTwo.HeightKernel.tateJoint_equiv
#check @PhaseTwo.HeightKernel.stable_iso
#print axioms PhaseTwo.HeightKernel.stable_iso
#check @PhaseTwo.HeightKernel.tatePart_stable
#print axioms PhaseTwo.HeightKernel.tatePart_stable
#check @PhaseTwo.HeightKernel.barPart_stable
#print axioms PhaseTwo.HeightKernel.barPart_stable
#check @PhaseTwo.HeightKernel.extJoint_exact
#print axioms PhaseTwo.HeightKernel.extJoint_exact
#check @PhaseTwo.HeightKernel.barJoint_exact
#print axioms PhaseTwo.HeightKernel.barJoint_exact
#check @PhaseTwo.HeightKernel.tateJoint_exact
#print axioms PhaseTwo.HeightKernel.tateJoint_exact
#check @PhaseTwo.HeightKernel.degree_ambient
#print axioms PhaseTwo.HeightKernel.degree_ambient
#check @PhaseTwo.HeightKernel.ambient_count
#print axioms PhaseTwo.HeightKernel.ambient_count
#check @PhaseTwo.HeightKernel.extDegreeKernel
#print axioms PhaseTwo.HeightKernel.extDegreeKernel
#check @PhaseTwo.HeightKernel.tateDegreeKernel
#print axioms PhaseTwo.HeightKernel.tateDegreeKernel
#check @PhaseTwo.HeightKernel.finite_intersection
#print axioms PhaseTwo.HeightKernel.finite_intersection
#check @PhaseTwo.HeightKernel.ext_kernel_finiteGood
#print axioms PhaseTwo.HeightKernel.ext_kernel_finiteGood
#check @PhaseTwo.HeightKernel.ext_kernel_count
#print axioms PhaseTwo.HeightKernel.ext_kernel_count
#check @PhaseTwo.HeightKernel.tate_kernel_finiteGood
#print axioms PhaseTwo.HeightKernel.tate_kernel_finiteGood
#check @PhaseTwo.HeightKernel.tate_kernel_count
#print axioms PhaseTwo.HeightKernel.tate_kernel_count
#check @PhaseTwo.HeightKernel.barDegreeKernel
#print axioms PhaseTwo.HeightKernel.barDegreeKernel
#check @PhaseTwo.HeightKernel.bar_action
#print axioms PhaseTwo.HeightKernel.bar_action
#check @PhaseTwo.HeightKernel.bar_kernel_comap
#print axioms PhaseTwo.HeightKernel.bar_kernel_comap
#check @PhaseTwo.HeightKernel.bar_kernel_finiteGood
#print axioms PhaseTwo.HeightKernel.bar_kernel_finiteGood
#check @PhaseTwo.HeightKernel.bar_kernel_count
#print axioms PhaseTwo.HeightKernel.bar_kernel_count
#check @PhaseTwo.HeightKernel.joint_closed
#print axioms PhaseTwo.HeightKernel.joint_closed
#check @PhaseTwo.HeightKernel.ext_joint_closed
#print axioms PhaseTwo.HeightKernel.ext_joint_closed
#check @PhaseTwo.HeightKernel.bar_joint_closed
#print axioms PhaseTwo.HeightKernel.bar_joint_closed
#check @PhaseTwo.HeightKernel.tate_joint_closed
#print axioms PhaseTwo.HeightKernel.tate_joint_closed
#check @PhaseTwo.HeightKernel.ext_joint_good
#print axioms PhaseTwo.HeightKernel.ext_joint_good
#check @PhaseTwo.HeightKernel.bar_joint_good
#print axioms PhaseTwo.HeightKernel.bar_joint_good
#check @PhaseTwo.HeightKernel.tate_joint_good
#print axioms PhaseTwo.HeightKernel.tate_joint_good
#check @PhaseTwo.HeightKernel.degree_zero_scalar
#print axioms PhaseTwo.HeightKernel.degree_zero_scalar
#check @PhaseTwo.HeightKernel.degree_zero_kernel
#print axioms PhaseTwo.HeightKernel.degree_zero_kernel
#check @PhaseTwo.HeightKernel.kernel_witness
#print axioms PhaseTwo.HeightKernel.kernel_witness
#check @PhaseTwo.HeightKernel.degree_row
#print axioms PhaseTwo.HeightKernel.degree_row
#check @PhaseTwo.HeightKernel.support
#print axioms PhaseTwo.HeightKernel.support
#check @PhaseTwo.HeightKernel.section_rank
#print axioms PhaseTwo.HeightKernel.section_rank
#check @PhaseTwo.HeightKernel.RankFormula
#print axioms PhaseTwo.HeightKernel.RankFormula
#check @PhaseTwo.HeightKernel.rank_step
#print axioms PhaseTwo.HeightKernel.rank_step
#check @PhaseTwo.HeightKernel.prefix_rank
#print axioms PhaseTwo.HeightKernel.prefix_rank
#check @PhaseTwo.HeightKernel.stage_multiplicity
#print axioms PhaseTwo.HeightKernel.stage_multiplicity
#check @PhaseTwo.HeightKernel.cumulative
#print axioms PhaseTwo.HeightKernel.cumulative
#check @PhaseTwo.HeightKernel.row
#print axioms PhaseTwo.HeightKernel.row
#check @PhaseTwo.HeightKernel.cumulative_step
#print axioms PhaseTwo.HeightKernel.cumulative_step
#check @PhaseTwo.HeightKernel.rank_filtered
#print axioms PhaseTwo.HeightKernel.rank_filtered
#check @PhaseTwo.HeightKernel.piece_rank
#print axioms PhaseTwo.HeightKernel.piece_rank
#check @PhaseTwo.HeightKernel.Counts
#print axioms PhaseTwo.HeightKernel.Counts
#check @PhaseTwo.HeightKernel.counts_of_rank
#print axioms PhaseTwo.HeightKernel.counts_of_rank
#check @PhaseTwo.HeightKernel.counts_of_finiteGood
#print axioms PhaseTwo.HeightKernel.counts_of_finiteGood
#check @PhaseTwo.HeightKernel.ext_joint_counts
#print axioms PhaseTwo.HeightKernel.ext_joint_counts
#check @PhaseTwo.HeightKernel.bar_joint_counts
#print axioms PhaseTwo.HeightKernel.bar_joint_counts
#check @PhaseTwo.HeightKernel.tate_joint_counts
#print axioms PhaseTwo.HeightKernel.tate_joint_counts
#check @PhaseTwo.HeightKernel.layer_add
#print axioms PhaseTwo.HeightKernel.layer_add
#check @PhaseTwo.HeightKernel.layer_multiplicity
#print axioms PhaseTwo.HeightKernel.layer_multiplicity
#check @PhaseTwo.HeightKernel.Realizes
#print axioms PhaseTwo.HeightKernel.Realizes
#check @PhaseTwo.HeightKernel.realizes
#print axioms PhaseTwo.HeightKernel.realizes
#check @PhaseTwo.HeightKernel.CountedAt
#print axioms PhaseTwo.HeightKernel.CountedAt
#check @PhaseTwo.HeightKernel.counted_at
#print axioms PhaseTwo.HeightKernel.counted_at
#check @PhaseTwo.HeightKernel.ext_joint_labels
#print axioms PhaseTwo.HeightKernel.ext_joint_labels
#check @PhaseTwo.HeightKernel.bar_joint_labels
#print axioms PhaseTwo.HeightKernel.bar_joint_labels
#check @PhaseTwo.HeightKernel.tate_joint_labels
#print axioms PhaseTwo.HeightKernel.tate_joint_labels
