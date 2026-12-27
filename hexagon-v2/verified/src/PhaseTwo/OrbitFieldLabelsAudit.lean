import PhaseTwo.OrbitFieldLabels

-- OrbitFieldLabelsSemilinear
#check @PhaseTwo.OrbitFieldLabels.coefficient
#print axioms PhaseTwo.OrbitFieldLabels.coefficient
#check @PhaseTwo.OrbitFieldLabels.coefficient_apply
#print axioms PhaseTwo.OrbitFieldLabels.coefficient_apply
#check @PhaseTwo.OrbitFieldLabels.coefficient_ground
#print axioms PhaseTwo.OrbitFieldLabels.coefficient_ground
#check @PhaseTwo.OrbitFieldLabels.coefficient_smul
#print axioms PhaseTwo.OrbitFieldLabels.coefficient_smul
#check @PhaseTwo.OrbitFieldLabels.coefficient_one
#print axioms PhaseTwo.OrbitFieldLabels.coefficient_one
#check @PhaseTwo.OrbitFieldLabels.coefficient_mul
#print axioms PhaseTwo.OrbitFieldLabels.coefficient_mul
#check @PhaseTwo.OrbitFieldLabels.coefficient_comp
#print axioms PhaseTwo.OrbitFieldLabels.coefficient_comp
#check @PhaseTwo.OrbitFieldLabels.coefficient_scalar
#print axioms PhaseTwo.OrbitFieldLabels.coefficient_scalar
#check @PhaseTwo.OrbitFieldLabels.translate
#print axioms PhaseTwo.OrbitFieldLabels.translate
#check @PhaseTwo.OrbitFieldLabels.translate_mem
#print axioms PhaseTwo.OrbitFieldLabels.translate_mem
#check @PhaseTwo.OrbitFieldLabels.translate_one
#print axioms PhaseTwo.OrbitFieldLabels.translate_one
#check @PhaseTwo.OrbitFieldLabels.translate_mul
#print axioms PhaseTwo.OrbitFieldLabels.translate_mul
#check @PhaseTwo.OrbitFieldLabels.translate_le
#print axioms PhaseTwo.OrbitFieldLabels.translate_le
#check @PhaseTwo.OrbitFieldLabels.translate_map
#print axioms PhaseTwo.OrbitFieldLabels.translate_map

-- OrbitFieldLabelsDescent
#check @PhaseTwo.OrbitFieldLabels.automorphism_span
#print axioms PhaseTwo.OrbitFieldLabels.automorphism_span
#check @PhaseTwo.OrbitFieldLabels.projection_sum
#print axioms PhaseTwo.OrbitFieldLabels.projection_sum
#check @PhaseTwo.OrbitFieldLabels.fixed_descent
#print axioms PhaseTwo.OrbitFieldLabels.fixed_descent
#check @PhaseTwo.OrbitFieldLabels.defined_iff
#print axioms PhaseTwo.OrbitFieldLabels.defined_iff

-- OrbitFieldLabelsOrbit
#check @PhaseTwo.OrbitFieldLabels.orbit_ground
#print axioms PhaseTwo.OrbitFieldLabels.orbit_ground
#check @PhaseTwo.OrbitFieldLabels.orbit_coefficient
#print axioms PhaseTwo.OrbitFieldLabels.orbit_coefficient
#check @PhaseTwo.OrbitFieldLabels.orbit_translate
#print axioms PhaseTwo.OrbitFieldLabels.orbit_translate

-- OrbitFieldLabelsTower
#check @PhaseTwo.OrbitFieldLabels.transition
#print axioms PhaseTwo.OrbitFieldLabels.transition
#check @PhaseTwo.OrbitFieldLabels.transition_apply
#print axioms PhaseTwo.OrbitFieldLabels.transition_apply
#check @PhaseTwo.OrbitFieldLabels.transition_extends
#print axioms PhaseTwo.OrbitFieldLabels.transition_extends
#check @PhaseTwo.OrbitFieldLabels.transition_smul
#print axioms PhaseTwo.OrbitFieldLabels.transition_smul
#check @PhaseTwo.OrbitFieldLabels.transition_map
#print axioms PhaseTwo.OrbitFieldLabels.transition_map
#check @PhaseTwo.OrbitFieldLabels.coefficient_transition
#print axioms PhaseTwo.OrbitFieldLabels.coefficient_transition
#check @PhaseTwo.OrbitFieldLabels.translate_transition
#print axioms PhaseTwo.OrbitFieldLabels.translate_transition
#check @PhaseTwo.OrbitFieldLabels.coefficient_restrict
#print axioms PhaseTwo.OrbitFieldLabels.coefficient_restrict
#check @PhaseTwo.OrbitFieldLabels.translate_restrict
#print axioms PhaseTwo.OrbitFieldLabels.translate_restrict

-- OrbitFieldLabelsTransfer
#check @PhaseTwo.OrbitFieldLabels.transfer_point
#print axioms PhaseTwo.OrbitFieldLabels.transfer_point
#check @PhaseTwo.OrbitFieldLabels.transfer_geometric
#print axioms PhaseTwo.OrbitFieldLabels.transfer_geometric
#check @PhaseTwo.OrbitFieldLabels.geometric_translate
#print axioms PhaseTwo.OrbitFieldLabels.geometric_translate

-- OrbitFieldLabelsComposition
#check @PhaseTwo.OrbitFieldLabels.ground_ext
#print axioms PhaseTwo.OrbitFieldLabels.ground_ext
#check @PhaseTwo.OrbitFieldLabels.transition_comp
#print axioms PhaseTwo.OrbitFieldLabels.transition_comp

-- OrbitFieldLabelsModels
#check @PhaseTwo.OrbitFieldLabels.coneModel
#print axioms PhaseTwo.OrbitFieldLabels.coneModel
#check @PhaseTwo.OrbitFieldLabels.groupModel
#print axioms PhaseTwo.OrbitFieldLabels.groupModel
#check @PhaseTwo.OrbitFieldLabels.coneCompatible
#print axioms PhaseTwo.OrbitFieldLabels.coneCompatible
#check @PhaseTwo.OrbitFieldLabels.groupCompatible
#print axioms PhaseTwo.OrbitFieldLabels.groupCompatible
#check @PhaseTwo.OrbitFieldLabels.coneTransition
#print axioms PhaseTwo.OrbitFieldLabels.coneTransition
#check @PhaseTwo.OrbitFieldLabels.groupTransition
#print axioms PhaseTwo.OrbitFieldLabels.groupTransition
#check @PhaseTwo.OrbitFieldLabels.coneTransition_extends
#print axioms PhaseTwo.OrbitFieldLabels.coneTransition_extends
#check @PhaseTwo.OrbitFieldLabels.groupTransition_extends
#print axioms PhaseTwo.OrbitFieldLabels.groupTransition_extends
#check @PhaseTwo.OrbitFieldLabels.cone_geometric
#print axioms PhaseTwo.OrbitFieldLabels.cone_geometric
#check @PhaseTwo.OrbitFieldLabels.group_geometric
#print axioms PhaseTwo.OrbitFieldLabels.group_geometric

-- OrbitFieldLabelsReflection
#check @PhaseTwo.OrbitFieldLabels.coneTransition_comp
#print axioms PhaseTwo.OrbitFieldLabels.coneTransition_comp
#check @PhaseTwo.OrbitFieldLabels.coneTransition_mem
#print axioms PhaseTwo.OrbitFieldLabels.coneTransition_mem
#check @PhaseTwo.OrbitFieldLabels.groupTransition_comp
#print axioms PhaseTwo.OrbitFieldLabels.groupTransition_comp
#check @PhaseTwo.OrbitFieldLabels.groupTransition_mem
#print axioms PhaseTwo.OrbitFieldLabels.groupTransition_mem

-- OrbitFieldLabelsAction
#check @PhaseTwo.OrbitFieldLabels.LabelAction
#print axioms PhaseTwo.OrbitFieldLabels.LabelAction
#check @PhaseTwo.OrbitFieldLabels.labelAction
#print axioms PhaseTwo.OrbitFieldLabels.labelAction
#check @PhaseTwo.OrbitFieldLabels.LabelAction.action
#print axioms PhaseTwo.OrbitFieldLabels.LabelAction.action
#check @PhaseTwo.OrbitFieldLabels.LabelAction.fixed
#print axioms PhaseTwo.OrbitFieldLabels.LabelAction.fixed
#check @PhaseTwo.OrbitFieldLabels.LabelAction.orbit
#print axioms PhaseTwo.OrbitFieldLabels.LabelAction.orbit
#check @PhaseTwo.OrbitFieldLabels.LabelAction.stabilizer
#print axioms PhaseTwo.OrbitFieldLabels.LabelAction.stabilizer
#check @PhaseTwo.OrbitFieldLabels.LabelAction.mem_stabilizer
#print axioms PhaseTwo.OrbitFieldLabels.LabelAction.mem_stabilizer
#check @PhaseTwo.OrbitFieldLabels.LabelAction.field
#print axioms PhaseTwo.OrbitFieldLabels.LabelAction.field
#check @PhaseTwo.OrbitFieldLabels.LabelAction.mem_field
#print axioms PhaseTwo.OrbitFieldLabels.LabelAction.mem_field
#check @PhaseTwo.OrbitFieldLabels.LabelAction.orbit_card
#print axioms PhaseTwo.OrbitFieldLabels.LabelAction.orbit_card
#check @PhaseTwo.OrbitFieldLabels.LabelAction.fixing_field
#print axioms PhaseTwo.OrbitFieldLabels.LabelAction.fixing_field
#check @PhaseTwo.OrbitFieldLabels.LabelAction.field_le_iff
#print axioms PhaseTwo.OrbitFieldLabels.LabelAction.field_le_iff
#check @PhaseTwo.OrbitFieldLabels.LabelAction.field_degree
#print axioms PhaseTwo.OrbitFieldLabels.LabelAction.field_degree

-- OrbitFieldLabelsMove
#check @PhaseTwo.OrbitFieldLabels.cone_translate
#print axioms PhaseTwo.OrbitFieldLabels.cone_translate
#check @PhaseTwo.OrbitFieldLabels.coneLabels
#print axioms PhaseTwo.OrbitFieldLabels.coneLabels
#check @PhaseTwo.OrbitFieldLabels.cone_move
#print axioms PhaseTwo.OrbitFieldLabels.cone_move
#check @PhaseTwo.OrbitFieldLabels.cone_move_base
#print axioms PhaseTwo.OrbitFieldLabels.cone_move_base
#check @PhaseTwo.OrbitFieldLabels.group_translate
#print axioms PhaseTwo.OrbitFieldLabels.group_translate
#check @PhaseTwo.OrbitFieldLabels.groupLabels
#print axioms PhaseTwo.OrbitFieldLabels.groupLabels
#check @PhaseTwo.OrbitFieldLabels.group_move
#print axioms PhaseTwo.OrbitFieldLabels.group_move
#check @PhaseTwo.OrbitFieldLabels.group_move_base
#print axioms PhaseTwo.OrbitFieldLabels.group_move_base

-- OrbitFieldLabelsPaired
#check @PhaseTwo.OrbitFieldLabels.coefficient_backward
#print axioms PhaseTwo.OrbitFieldLabels.coefficient_backward
#check @PhaseTwo.OrbitFieldLabels.coefficient_forward
#print axioms PhaseTwo.OrbitFieldLabels.coefficient_forward
#check @PhaseTwo.OrbitFieldLabels.order_move
#print axioms PhaseTwo.OrbitFieldLabels.order_move
#check @PhaseTwo.OrbitFieldLabels.inverse_move
#print axioms PhaseTwo.OrbitFieldLabels.inverse_move
#check @PhaseTwo.OrbitFieldLabels.order_stabilizer
#print axioms PhaseTwo.OrbitFieldLabels.order_stabilizer
#check @PhaseTwo.OrbitFieldLabels.order_field
#print axioms PhaseTwo.OrbitFieldLabels.order_field

-- OrbitFieldLabelsRelative
#check @PhaseTwo.OrbitFieldLabels.forall_restrict
#print axioms PhaseTwo.OrbitFieldLabels.forall_restrict
#check @PhaseTwo.OrbitFieldLabels.relative_descent
#print axioms PhaseTwo.OrbitFieldLabels.relative_descent
#check @PhaseTwo.OrbitFieldLabels.isoOfRange
#print axioms PhaseTwo.OrbitFieldLabels.isoOfRange
#check @PhaseTwo.OrbitFieldLabels.isoOfRange_apply
#print axioms PhaseTwo.OrbitFieldLabels.isoOfRange_apply

-- OrbitFieldLabelsExtension
#check @PhaseTwo.OrbitFieldLabels.coneExtend
#print axioms PhaseTwo.OrbitFieldLabels.coneExtend
#check @PhaseTwo.OrbitFieldLabels.coneExtend_apply
#print axioms PhaseTwo.OrbitFieldLabels.coneExtend_apply
#check @PhaseTwo.OrbitFieldLabels.coneExtend_base
#print axioms PhaseTwo.OrbitFieldLabels.coneExtend_base
#check @PhaseTwo.OrbitFieldLabels.coneExtend_move
#print axioms PhaseTwo.OrbitFieldLabels.coneExtend_move
#check @PhaseTwo.OrbitFieldLabels.coneExtend_comp
#print axioms PhaseTwo.OrbitFieldLabels.coneExtend_comp
#check @PhaseTwo.OrbitFieldLabels.groupExtend
#print axioms PhaseTwo.OrbitFieldLabels.groupExtend
#check @PhaseTwo.OrbitFieldLabels.groupExtend_apply
#print axioms PhaseTwo.OrbitFieldLabels.groupExtend_apply
#check @PhaseTwo.OrbitFieldLabels.groupExtend_base
#print axioms PhaseTwo.OrbitFieldLabels.groupExtend_base
#check @PhaseTwo.OrbitFieldLabels.groupExtend_move
#print axioms PhaseTwo.OrbitFieldLabels.groupExtend_move
#check @PhaseTwo.OrbitFieldLabels.groupExtend_comp
#print axioms PhaseTwo.OrbitFieldLabels.groupExtend_comp

-- OrbitFieldLabelsSquare
#check @PhaseTwo.OrbitFieldLabels.transition_backward
#print axioms PhaseTwo.OrbitFieldLabels.transition_backward
#check @PhaseTwo.OrbitFieldLabels.transition_forward
#print axioms PhaseTwo.OrbitFieldLabels.transition_forward
#check @PhaseTwo.OrbitFieldLabels.order_extend
#print axioms PhaseTwo.OrbitFieldLabels.order_extend

-- OrbitFieldLabelsFixed
#check @PhaseTwo.OrbitFieldLabels.cone_base_range
#print axioms PhaseTwo.OrbitFieldLabels.cone_base_range
#check @PhaseTwo.OrbitFieldLabels.coneFixed
#print axioms PhaseTwo.OrbitFieldLabels.coneFixed
#check @PhaseTwo.OrbitFieldLabels.coneFixed_apply
#print axioms PhaseTwo.OrbitFieldLabels.coneFixed_apply
#check @PhaseTwo.OrbitFieldLabels.group_base_range
#print axioms PhaseTwo.OrbitFieldLabels.group_base_range
#check @PhaseTwo.OrbitFieldLabels.groupFixed
#print axioms PhaseTwo.OrbitFieldLabels.groupFixed
#check @PhaseTwo.OrbitFieldLabels.groupFixed_apply
#print axioms PhaseTwo.OrbitFieldLabels.groupFixed_apply
#check @PhaseTwo.OrbitFieldLabels.order_fixed
#print axioms PhaseTwo.OrbitFieldLabels.order_fixed

-- OrbitFieldLabelsMinimal
#check @PhaseTwo.OrbitFieldLabels.cone_defined_iff
#print axioms PhaseTwo.OrbitFieldLabels.cone_defined_iff
#check @PhaseTwo.OrbitFieldLabels.coneOver
#print axioms PhaseTwo.OrbitFieldLabels.coneOver
#check @PhaseTwo.OrbitFieldLabels.coneOver_apply
#print axioms PhaseTwo.OrbitFieldLabels.coneOver_apply
#check @PhaseTwo.OrbitFieldLabels.cone_field_of_definition
#print axioms PhaseTwo.OrbitFieldLabels.cone_field_of_definition
#check @PhaseTwo.OrbitFieldLabels.cone_degree
#print axioms PhaseTwo.OrbitFieldLabels.cone_degree
#check @PhaseTwo.OrbitFieldLabels.group_defined_iff
#print axioms PhaseTwo.OrbitFieldLabels.group_defined_iff
#check @PhaseTwo.OrbitFieldLabels.groupOver
#print axioms PhaseTwo.OrbitFieldLabels.groupOver
#check @PhaseTwo.OrbitFieldLabels.groupOver_apply
#print axioms PhaseTwo.OrbitFieldLabels.groupOver_apply
#check @PhaseTwo.OrbitFieldLabels.group_field_of_definition
#print axioms PhaseTwo.OrbitFieldLabels.group_field_of_definition
#check @PhaseTwo.OrbitFieldLabels.group_degree
#print axioms PhaseTwo.OrbitFieldLabels.group_degree

-- OrbitFieldLabelsOnto
#check @PhaseTwo.OrbitFieldLabels.coneTransition_onto
#print axioms PhaseTwo.OrbitFieldLabels.coneTransition_onto
#check @PhaseTwo.OrbitFieldLabels.coneExtend_onto
#print axioms PhaseTwo.OrbitFieldLabels.coneExtend_onto
#check @PhaseTwo.OrbitFieldLabels.groupExtend_onto
#print axioms PhaseTwo.OrbitFieldLabels.groupExtend_onto

-- OrbitFieldLabelsSeparable
#check @PhaseTwo.OrbitFieldLabels.separable_fixed
#print axioms PhaseTwo.OrbitFieldLabels.separable_fixed
#check @PhaseTwo.OrbitFieldLabels.LabelAction.separable
#print axioms PhaseTwo.OrbitFieldLabels.LabelAction.separable
#check @PhaseTwo.OrbitFieldLabels.LabelAction.mem_separable
#print axioms PhaseTwo.OrbitFieldLabels.LabelAction.mem_separable
#check @PhaseTwo.OrbitFieldLabels.LabelAction.separable_le
#print axioms PhaseTwo.OrbitFieldLabels.LabelAction.separable_le

-- OrbitFieldLabelsCompare
#check @PhaseTwo.OrbitFieldLabels.LabelAction.fixes_image
#print axioms PhaseTwo.OrbitFieldLabels.LabelAction.fixes_image
#check @PhaseTwo.OrbitFieldLabels.LabelAction.fixes_restrict
#print axioms PhaseTwo.OrbitFieldLabels.LabelAction.fixes_restrict
#check @PhaseTwo.OrbitFieldLabels.LabelAction.fixed_image_iff
#print axioms PhaseTwo.OrbitFieldLabels.LabelAction.fixed_image_iff
#check @PhaseTwo.OrbitFieldLabels.LabelAction.orbit_bijOn
#print axioms PhaseTwo.OrbitFieldLabels.LabelAction.orbit_bijOn
#check @PhaseTwo.OrbitFieldLabels.LabelAction.image_field
#print axioms PhaseTwo.OrbitFieldLabels.LabelAction.image_field
#check @PhaseTwo.OrbitFieldLabels.LabelAction.image_degree
#print axioms PhaseTwo.OrbitFieldLabels.LabelAction.image_degree

-- OrbitFieldLabelsSubfield
#check @PhaseTwo.OrbitFieldLabels.cone_ascend
#print axioms PhaseTwo.OrbitFieldLabels.cone_ascend
#check @PhaseTwo.OrbitFieldLabels.cone_subfield
#print axioms PhaseTwo.OrbitFieldLabels.cone_subfield
#check @PhaseTwo.OrbitFieldLabels.group_ascend
#print axioms PhaseTwo.OrbitFieldLabels.group_ascend
#check @PhaseTwo.OrbitFieldLabels.group_subfield
#print axioms PhaseTwo.OrbitFieldLabels.group_subfield

-- OrbitFieldLabelsImage
#check @PhaseTwo.OrbitFieldLabels.cone_image_field
#print axioms PhaseTwo.OrbitFieldLabels.cone_image_field
#check @PhaseTwo.OrbitFieldLabels.cone_relative_ascent
#print axioms PhaseTwo.OrbitFieldLabels.cone_relative_ascent
#check @PhaseTwo.OrbitFieldLabels.cone_image_ascent
#print axioms PhaseTwo.OrbitFieldLabels.cone_image_ascent
#check @PhaseTwo.OrbitFieldLabels.group_image_field
#print axioms PhaseTwo.OrbitFieldLabels.group_image_field
#check @PhaseTwo.OrbitFieldLabels.group_relative_ascent
#print axioms PhaseTwo.OrbitFieldLabels.group_relative_ascent
#check @PhaseTwo.OrbitFieldLabels.group_image_ascent
#print axioms PhaseTwo.OrbitFieldLabels.group_image_ascent

-- OrbitFieldLabelsSplitting
#check @PhaseTwo.OrbitFieldLabels.splitting
#print axioms PhaseTwo.OrbitFieldLabels.splitting

-- OrbitFieldLabelsClosed
#check @PhaseTwo.OrbitFieldLabels.cone_closed_iff
#print axioms PhaseTwo.OrbitFieldLabels.cone_closed_iff
#check @PhaseTwo.OrbitFieldLabels.cone_closed_degree
#print axioms PhaseTwo.OrbitFieldLabels.cone_closed_degree
#check @PhaseTwo.OrbitFieldLabels.cone_closed_fixed
#print axioms PhaseTwo.OrbitFieldLabels.cone_closed_fixed
#check @PhaseTwo.OrbitFieldLabels.group_closed_iff
#print axioms PhaseTwo.OrbitFieldLabels.group_closed_iff
#check @PhaseTwo.OrbitFieldLabels.group_closed_degree
#print axioms PhaseTwo.OrbitFieldLabels.group_closed_degree
#check @PhaseTwo.OrbitFieldLabels.group_closed_fixed
#print axioms PhaseTwo.OrbitFieldLabels.group_closed_fixed

-- OrbitFieldLabelsCriterion
#check @PhaseTwo.OrbitFieldLabels.cone_closed_over
#print axioms PhaseTwo.OrbitFieldLabels.cone_closed_over
#check @PhaseTwo.OrbitFieldLabels.coneClosed
#print axioms PhaseTwo.OrbitFieldLabels.coneClosed
#check @PhaseTwo.OrbitFieldLabels.coneClosed_apply
#print axioms PhaseTwo.OrbitFieldLabels.coneClosed_apply
#check @PhaseTwo.OrbitFieldLabels.coneSubfield
#print axioms PhaseTwo.OrbitFieldLabels.coneSubfield
#check @PhaseTwo.OrbitFieldLabels.coneSubfield_apply
#print axioms PhaseTwo.OrbitFieldLabels.coneSubfield_apply
#check @PhaseTwo.OrbitFieldLabels.group_closed_over
#print axioms PhaseTwo.OrbitFieldLabels.group_closed_over
#check @PhaseTwo.OrbitFieldLabels.groupClosed
#print axioms PhaseTwo.OrbitFieldLabels.groupClosed
#check @PhaseTwo.OrbitFieldLabels.groupClosed_apply
#print axioms PhaseTwo.OrbitFieldLabels.groupClosed_apply
#check @PhaseTwo.OrbitFieldLabels.groupSubfield
#print axioms PhaseTwo.OrbitFieldLabels.groupSubfield
#check @PhaseTwo.OrbitFieldLabels.groupSubfield_apply
#print axioms PhaseTwo.OrbitFieldLabels.groupSubfield_apply
#check @PhaseTwo.OrbitFieldLabels.order_closed
#print axioms PhaseTwo.OrbitFieldLabels.order_closed
#check @PhaseTwo.OrbitFieldLabels.order_subfield
#print axioms PhaseTwo.OrbitFieldLabels.order_subfield
#check @PhaseTwo.OrbitFieldLabels.order_separable
#print axioms PhaseTwo.OrbitFieldLabels.order_separable

-- OrbitFieldLabelsField
#check @PhaseTwo.OrbitFieldLabels.LabelAction.finite_separable
#print axioms PhaseTwo.OrbitFieldLabels.LabelAction.finite_separable
#check @PhaseTwo.OrbitFieldLabels.LabelAction.FieldOfDefinition
#print axioms PhaseTwo.OrbitFieldLabels.LabelAction.FieldOfDefinition
#check @PhaseTwo.OrbitFieldLabels.LabelAction.descends
#print axioms PhaseTwo.OrbitFieldLabels.LabelAction.descends

-- OrbitFieldLabels
#check @PhaseTwo.OrbitFieldLabels.cone_unique
#print axioms PhaseTwo.OrbitFieldLabels.cone_unique
#check @PhaseTwo.OrbitFieldLabels.cone_field
#print axioms PhaseTwo.OrbitFieldLabels.cone_field
#check @PhaseTwo.OrbitFieldLabels.group_unique
#print axioms PhaseTwo.OrbitFieldLabels.group_unique
#check @PhaseTwo.OrbitFieldLabels.group_field
#print axioms PhaseTwo.OrbitFieldLabels.group_field
#check @PhaseTwo.OrbitFieldLabels.theoremC_labels
#print axioms PhaseTwo.OrbitFieldLabels.theoremC_labels
