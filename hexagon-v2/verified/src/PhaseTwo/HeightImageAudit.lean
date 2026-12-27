import PhaseTwo.HeightImage

-- HeightImageComponent
#check @PhaseTwo.HeightImage.Retained
#print axioms PhaseTwo.HeightImage.Retained
#check @PhaseTwo.HeightImage.reflect_equal
#print axioms PhaseTwo.HeightImage.reflect_equal
#check @PhaseTwo.HeightImage.propagate
#print axioms PhaseTwo.HeightImage.propagate
#check @PhaseTwo.HeightImage.retained_iff
#print axioms PhaseTwo.HeightImage.retained_iff
#check @PhaseTwo.HeightImage.retained_height
#print axioms PhaseTwo.HeightImage.retained_height

-- HeightImageProper
#check @PhaseTwo.HeightImage.signed_image
#print axioms PhaseTwo.HeightImage.signed_image
#check @PhaseTwo.HeightImage.id_matches
#print axioms PhaseTwo.HeightImage.id_matches
#check @PhaseTwo.HeightImage.outside_nonempty
#print axioms PhaseTwo.HeightImage.outside_nonempty
#check @PhaseTwo.HeightImage.no_positive
#print axioms PhaseTwo.HeightImage.no_positive
#check @PhaseTwo.HeightImage.not_surjective
#print axioms PhaseTwo.HeightImage.not_surjective

-- HeightImageDrop
#check @PhaseTwo.HeightImage.top
#print axioms PhaseTwo.HeightImage.top
#check @PhaseTwo.HeightImage.drop_iff
#print axioms PhaseTwo.HeightImage.drop_iff
#check @PhaseTwo.HeightImage.drop
#print axioms PhaseTwo.HeightImage.drop

-- HeightImageField
#check @PhaseTwo.HeightImage.AbsolutelyIrreducible
#print axioms PhaseTwo.HeightImage.AbsolutelyIrreducible
#check @PhaseTwo.HeightImage.proper_extension
#print axioms PhaseTwo.HeightImage.proper_extension
#check @PhaseTwo.HeightImage.irreducible_of_aligned
#print axioms PhaseTwo.HeightImage.irreducible_of_aligned
#check @PhaseTwo.HeightImage.drop_geometric
#print axioms PhaseTwo.HeightImage.drop_geometric
#check @PhaseTwo.HeightImage.drop_field
#print axioms PhaseTwo.HeightImage.drop_field

-- HeightImageGraded
#check @PhaseTwo.HeightImage.OnlyZero
#print axioms PhaseTwo.HeightImage.OnlyZero
#check @PhaseTwo.HeightImage.onlyZero_of_drop
#print axioms PhaseTwo.HeightImage.onlyZero_of_drop
#check @PhaseTwo.HeightImage.grade_zero
#print axioms PhaseTwo.HeightImage.grade_zero
#check @PhaseTwo.HeightImage.range_zero
#print axioms PhaseTwo.HeightImage.range_zero
#check @PhaseTwo.HeightImage.irreducible
#print axioms PhaseTwo.HeightImage.irreducible
#check @PhaseTwo.HeightImage.irreducible_half
#print axioms PhaseTwo.HeightImage.irreducible_half
#check @PhaseTwo.HeightImage.graded_Ext
#print axioms PhaseTwo.HeightImage.graded_Ext
#check @PhaseTwo.HeightImage.graded_H
#print axioms PhaseTwo.HeightImage.graded_H
#check @PhaseTwo.HeightImage.graded_T
#print axioms PhaseTwo.HeightImage.graded_T

-- HeightImageEvaluation
#check @PhaseTwo.HeightImage.functional
#print axioms PhaseTwo.HeightImage.functional
#check @PhaseTwo.HeightImage.coeffAt
#print axioms PhaseTwo.HeightImage.coeffAt
#check @PhaseTwo.HeightImage.coeffAt_apply
#print axioms PhaseTwo.HeightImage.coeffAt_apply
#check @PhaseTwo.HeightImage.coeffAt_translate
#print axioms PhaseTwo.HeightImage.coeffAt_translate
#check @PhaseTwo.HeightImage.coeffAt_proj
#print axioms PhaseTwo.HeightImage.coeffAt_proj
#check @PhaseTwo.HeightImage.coeffAt_ne
#print axioms PhaseTwo.HeightImage.coeffAt_ne

-- HeightImageTop
#check @PhaseTwo.HeightImage.coeffAt_detects
#print axioms PhaseTwo.HeightImage.coeffAt_detects
#check @PhaseTwo.HeightImage.coeffAt_proportional
#print axioms PhaseTwo.HeightImage.coeffAt_proportional

-- HeightImageDiagonal
#check @PhaseTwo.HeightImage.NonzeroAt
#print axioms PhaseTwo.HeightImage.NonzeroAt
#check @PhaseTwo.HeightImage.rowMap
#print axioms PhaseTwo.HeightImage.rowMap
#check @PhaseTwo.HeightImage.rowMap_val
#print axioms PhaseTwo.HeightImage.rowMap_val
#check @PhaseTwo.HeightImage.transfer_one
#print axioms PhaseTwo.HeightImage.transfer_one
#check @PhaseTwo.HeightImage.transfer
#print axioms PhaseTwo.HeightImage.transfer

-- HeightImageRows
#check @PhaseTwo.HeightImage.Supported
#print axioms PhaseTwo.HeightImage.Supported
#check @PhaseTwo.HeightImage.diagonal
#print axioms PhaseTwo.HeightImage.diagonal
#check @PhaseTwo.HeightImage.supported
#print axioms PhaseTwo.HeightImage.supported

-- HeightImagePosition
#check @PhaseTwo.HeightImage.Standard
#print axioms PhaseTwo.HeightImage.Standard
#check @PhaseTwo.HeightImage.standard
#print axioms PhaseTwo.HeightImage.standard
#check @PhaseTwo.HeightImage.Standard.upper
#print axioms PhaseTwo.HeightImage.Standard.upper
#check @PhaseTwo.HeightImage.normalizer_top
#print axioms PhaseTwo.HeightImage.normalizer_top
#check @PhaseTwo.HeightImage.self_dual
#print axioms PhaseTwo.HeightImage.self_dual
#check @PhaseTwo.HeightImage.Standard.label
#print axioms PhaseTwo.HeightImage.Standard.label

-- HeightImageSections
#check @PhaseTwo.HeightImage.eval_induced
#print axioms PhaseTwo.HeightImage.eval_induced
#check @PhaseTwo.HeightImage.eval_leading
#print axioms PhaseTwo.HeightImage.eval_leading
#check @PhaseTwo.HeightImage.Standard.sections
#print axioms PhaseTwo.HeightImage.Standard.sections

-- HeightImageExact
#check @PhaseTwo.HeightImage.single_lift
#print axioms PhaseTwo.HeightImage.single_lift
#check @PhaseTwo.HeightImage.exact_image
#print axioms PhaseTwo.HeightImage.exact_image

-- HeightImageTate
#check @PhaseTwo.HeightImage.tate_class_action
#print axioms PhaseTwo.HeightImage.tate_class_action
#check @PhaseTwo.HeightImage.pull_class_ne
#print axioms PhaseTwo.HeightImage.pull_class_ne
#check @PhaseTwo.HeightImage.extremal_on_levi
#print axioms PhaseTwo.HeightImage.extremal_on_levi
#check @PhaseTwo.HeightImage.tate_nonzero
#print axioms PhaseTwo.HeightImage.tate_nonzero

-- HeightImageCohomology
#check @PhaseTwo.HeightImage.of_rational_iso
#print axioms PhaseTwo.HeightImage.of_rational_iso
#check @PhaseTwo.HeightImage.ext_nonzero
#print axioms PhaseTwo.HeightImage.ext_nonzero
#check @PhaseTwo.HeightImage.bar_nonzero
#print axioms PhaseTwo.HeightImage.bar_nonzero

-- HeightImageGeometric
#check @PhaseTwo.HeightImage.geom_preserves
#print axioms PhaseTwo.HeightImage.geom_preserves
#check @PhaseTwo.HeightImage.geometric_image
#print axioms PhaseTwo.HeightImage.geometric_image
#check @PhaseTwo.HeightImage.ext_over
#print axioms PhaseTwo.HeightImage.ext_over
#check @PhaseTwo.HeightImage.tate_over
#print axioms PhaseTwo.HeightImage.tate_over
#check @PhaseTwo.HeightImage.bar_over
#print axioms PhaseTwo.HeightImage.bar_over
#check @PhaseTwo.HeightImage.geometric_Ext
#print axioms PhaseTwo.HeightImage.geometric_Ext
#check @PhaseTwo.HeightImage.geometric_T
#print axioms PhaseTwo.HeightImage.geometric_T
#check @PhaseTwo.HeightImage.geometric_H
#print axioms PhaseTwo.HeightImage.geometric_H

-- HeightImageScalar
#check @PhaseTwo.HeightImage.scalar_range
#print axioms PhaseTwo.HeightImage.scalar_range
#check @PhaseTwo.HeightImage.untwist_range
#print axioms PhaseTwo.HeightImage.untwist_range
#check @PhaseTwo.HeightImage.compare_range
#print axioms PhaseTwo.HeightImage.compare_range

-- HeightImageRead
#check @PhaseTwo.HeightImage.read
#print axioms PhaseTwo.HeightImage.read
#check @PhaseTwo.HeightImage.read_injective
#print axioms PhaseTwo.HeightImage.read_injective
#check @PhaseTwo.HeightImage.read_scalar
#print axioms PhaseTwo.HeightImage.read_scalar

-- HeightImageConnected
#check @PhaseTwo.HeightImage.read_grade
#print axioms PhaseTwo.HeightImage.read_grade
#check @PhaseTwo.HeightImage.read_constant
#print axioms PhaseTwo.HeightImage.read_constant
#check @PhaseTwo.HeightImage.connected
#print axioms PhaseTwo.HeightImage.connected
#check @PhaseTwo.HeightImage.range_bot
#print axioms PhaseTwo.HeightImage.range_bot

-- HeightImageTest
#check @PhaseTwo.HeightImage.read_criterion
#print axioms PhaseTwo.HeightImage.read_criterion
#check @PhaseTwo.HeightImage.layers_Ext
#print axioms PhaseTwo.HeightImage.layers_Ext
#check @PhaseTwo.HeightImage.layers_T
#print axioms PhaseTwo.HeightImage.layers_T
#check @PhaseTwo.HeightImage.layers_H
#print axioms PhaseTwo.HeightImage.layers_H

-- HeightImageGround
#check @PhaseTwo.HeightImage.ground_Ext
#print axioms PhaseTwo.HeightImage.ground_Ext
#check @PhaseTwo.HeightImage.ground_T
#print axioms PhaseTwo.HeightImage.ground_T
#check @PhaseTwo.HeightImage.ground_H
#print axioms PhaseTwo.HeightImage.ground_H

-- HeightImageIrreducible
#check @PhaseTwo.HeightImage.connected_Ext
#print axioms PhaseTwo.HeightImage.connected_Ext
#check @PhaseTwo.HeightImage.connected_T
#print axioms PhaseTwo.HeightImage.connected_T
#check @PhaseTwo.HeightImage.connected_H
#print axioms PhaseTwo.HeightImage.connected_H
#check @PhaseTwo.HeightImage.constants_Ext
#print axioms PhaseTwo.HeightImage.constants_Ext
#check @PhaseTwo.HeightImage.constants_T
#print axioms PhaseTwo.HeightImage.constants_T
#check @PhaseTwo.HeightImage.constants_H
#print axioms PhaseTwo.HeightImage.constants_H

-- HeightImageComponents
#check @PhaseTwo.HeightImage.WholeComponents
#print axioms PhaseTwo.HeightImage.WholeComponents
#check @PhaseTwo.HeightImage.retained_all_iff
#print axioms PhaseTwo.HeightImage.retained_all_iff
#check @PhaseTwo.HeightImage.supported_all_iff
#print axioms PhaseTwo.HeightImage.supported_all_iff
#check @PhaseTwo.HeightImage.surjective_iff
#print axioms PhaseTwo.HeightImage.surjective_iff

-- HeightImageSpan
#check @PhaseTwo.HeightImage.retainedSpace
#print axioms PhaseTwo.HeightImage.retainedSpace
#check @PhaseTwo.HeightImage.untwist_sum
#print axioms PhaseTwo.HeightImage.untwist_sum
#check @PhaseTwo.HeightImage.read_spans
#print axioms PhaseTwo.HeightImage.read_spans
#check @PhaseTwo.HeightImage.read_surjective_iff
#print axioms PhaseTwo.HeightImage.read_surjective_iff

-- HeightImageStrict
#check @PhaseTwo.HeightImage.StrictOnto
#print axioms PhaseTwo.HeightImage.StrictOnto
#check @PhaseTwo.HeightImage.strict_iff_rees
#print axioms PhaseTwo.HeightImage.strict_iff_rees
#check @PhaseTwo.HeightImage.strict_iff_gr
#print axioms PhaseTwo.HeightImage.strict_iff_gr
#check @PhaseTwo.HeightImage.negative
#print axioms PhaseTwo.HeightImage.negative

-- HeightImageCharacterization
#check @PhaseTwo.HeightImage.Characterization
#print axioms PhaseTwo.HeightImage.Characterization
#check @PhaseTwo.HeightImage.characterize
#print axioms PhaseTwo.HeightImage.characterize

-- HeightImageApplications
#check @PhaseTwo.HeightImage.characterize_Ext
#print axioms PhaseTwo.HeightImage.characterize_Ext
#check @PhaseTwo.HeightImage.characterize_T
#print axioms PhaseTwo.HeightImage.characterize_T
#check @PhaseTwo.HeightImage.characterize_H
#print axioms PhaseTwo.HeightImage.characterize_H

-- HeightImage
#check @PhaseTwo.HeightImage.classify
#print axioms PhaseTwo.HeightImage.classify
#check @PhaseTwo.HeightImage.proper_components
#print axioms PhaseTwo.HeightImage.proper_components
#check @PhaseTwo.HeightImage.proper_surjective_iff
#print axioms PhaseTwo.HeightImage.proper_surjective_iff
