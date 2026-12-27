import PhaseTwo.LayerSplitLinear
import PhaseTwo.LayerSplitScalar
import PhaseTwo.LayerSplitExt
import PhaseTwo.LayerSplitBar
import PhaseTwo.LayerSplitTate
import PhaseTwo.LayerSplitMap
import PhaseTwo.LayerSplitLabel
import PhaseTwo.LayerSplitSupport
import PhaseTwo.LayerSplitOrbit
import PhaseTwo.LayerSplitCompatible
import PhaseTwo.LayerSplitArrow
import PhaseTwo.LayerSplitFamily
import PhaseTwo.LayerSplitWeight
import PhaseTwo.LayerSplitMarked
import PhaseTwo.LayerSplitModels
import PhaseTwo.LayerSplitAligned
import PhaseTwo.LayerSplitTargetExt
import PhaseTwo.LayerSplitTargetBar
import PhaseTwo.LayerSplitTargetTate
import PhaseTwo.LayerSplitJoint
import PhaseTwo.LayerSplitJointExt
import PhaseTwo.LayerSplitJointBar
import PhaseTwo.LayerSplitJointTate
import PhaseTwo.LayerSplitStar
import PhaseTwo.LayerSplitMatch
import PhaseTwo.LayerSplitExact
import PhaseTwo.LayerSplitAll
import PhaseTwo.LayerSplitGalois

open PhaseTwo.LayerSplit

#check @PhaseTwo.LayerSplit.slice_commutes
#print axioms PhaseTwo.LayerSplit.slice_commutes
#check @PhaseTwo.LayerSplit.extract
#print axioms PhaseTwo.LayerSplit.extract
#check @PhaseTwo.LayerSplit.extract_apply
#print axioms PhaseTwo.LayerSplit.extract_apply
#check @PhaseTwo.LayerSplit.extract_test
#print axioms PhaseTwo.LayerSplit.extract_test
#check @PhaseTwo.LayerSplit.extract_left
#print axioms PhaseTwo.LayerSplit.extract_left
#check @PhaseTwo.LayerSplit.split_exact
#print axioms PhaseTwo.LayerSplit.split_exact
#check @PhaseTwo.LayerSplit.scalar
#print axioms PhaseTwo.LayerSplit.scalar
#check @PhaseTwo.LayerSplit.of_split
#print axioms PhaseTwo.LayerSplit.of_split
#check @PhaseTwo.LayerSplit.ext_split_chart
#print axioms PhaseTwo.LayerSplit.ext_split_chart
#check @PhaseTwo.LayerSplit.ext_split
#print axioms PhaseTwo.LayerSplit.ext_split
#check @PhaseTwo.LayerSplit.bar_split_chart
#print axioms PhaseTwo.LayerSplit.bar_split_chart
#check @PhaseTwo.LayerSplit.bar_split
#print axioms PhaseTwo.LayerSplit.bar_split
#check @PhaseTwo.LayerSplit.tate_split_chart
#print axioms PhaseTwo.LayerSplit.tate_split_chart
#check @PhaseTwo.LayerSplit.tate_split
#print axioms PhaseTwo.LayerSplit.tate_split
#check @PhaseTwo.LayerSplit.transport
#print axioms PhaseTwo.LayerSplit.transport
#check @PhaseTwo.LayerSplit.transport_apply
#print axioms PhaseTwo.LayerSplit.transport_apply
#check @PhaseTwo.LayerSplit.transport_test
#print axioms PhaseTwo.LayerSplit.transport_test
#check @PhaseTwo.LayerSplit.extract_transport
#print axioms PhaseTwo.LayerSplit.extract_transport
#check @PhaseTwo.LayerSplit.supported
#print axioms PhaseTwo.LayerSplit.supported
#check @PhaseTwo.LayerSplit.supported_stable
#print axioms PhaseTwo.LayerSplit.supported_stable
#check @PhaseTwo.LayerSplit.off_diagonal
#print axioms PhaseTwo.LayerSplit.off_diagonal
#check @PhaseTwo.LayerSplit.map_supported
#print axioms PhaseTwo.LayerSplit.map_supported
#check @PhaseTwo.LayerSplit.Presentation
#print axioms PhaseTwo.LayerSplit.Presentation
#check @PhaseTwo.LayerSplit.Presentation.atWeights
#print axioms PhaseTwo.LayerSplit.Presentation.atWeights
#check @PhaseTwo.LayerSplit.Presentation.mem
#print axioms PhaseTwo.LayerSplit.Presentation.mem
#check @PhaseTwo.LayerSplit.Presentation.stable
#print axioms PhaseTwo.LayerSplit.Presentation.stable
#check @PhaseTwo.LayerSplit.Presentation.natural
#print axioms PhaseTwo.LayerSplit.Presentation.natural
#check @PhaseTwo.LayerSplit.Presentation.independent
#print axioms PhaseTwo.LayerSplit.Presentation.independent
#check @PhaseTwo.LayerSplit.pair_action
#print axioms PhaseTwo.LayerSplit.pair_action
#check @PhaseTwo.LayerSplit.fromGrouped
#print axioms PhaseTwo.LayerSplit.fromGrouped
#check @PhaseTwo.LayerSplit.labels
#print axioms PhaseTwo.LayerSplit.labels
#check @PhaseTwo.LayerSplit.mem_labels
#print axioms PhaseTwo.LayerSplit.mem_labels
#check @PhaseTwo.LayerSplit.orbit_space
#print axioms PhaseTwo.LayerSplit.orbit_space
#check @PhaseTwo.LayerSplit.Compatible
#print axioms PhaseTwo.LayerSplit.Compatible
#check @PhaseTwo.LayerSplit.Compatible.left_preimage
#print axioms PhaseTwo.LayerSplit.Compatible.left_preimage
#check @PhaseTwo.LayerSplit.Compatible.left_image
#print axioms PhaseTwo.LayerSplit.Compatible.left_image
#check @PhaseTwo.LayerSplit.Compatible.right_image
#print axioms PhaseTwo.LayerSplit.Compatible.right_image
#check @PhaseTwo.LayerSplit.Compatible.right_preimage
#print axioms PhaseTwo.LayerSplit.Compatible.right_preimage
#check @PhaseTwo.LayerSplit.Compatible.left_inside
#print axioms PhaseTwo.LayerSplit.Compatible.left_inside
#check @PhaseTwo.LayerSplit.arrow
#print axioms PhaseTwo.LayerSplit.arrow
#check @PhaseTwo.LayerSplit.arrow_apply
#print axioms PhaseTwo.LayerSplit.arrow_apply
#check @PhaseTwo.LayerSplit.restriction
#print axioms PhaseTwo.LayerSplit.restriction
#check @PhaseTwo.LayerSplit.restriction_test
#print axioms PhaseTwo.LayerSplit.restriction_test
#check @PhaseTwo.LayerSplit.restriction_action
#print axioms PhaseTwo.LayerSplit.restriction_action
#check @PhaseTwo.LayerSplit.arrow_test
#print axioms PhaseTwo.LayerSplit.arrow_test
#check @PhaseTwo.LayerSplit.Compatible.sequence
#print axioms PhaseTwo.LayerSplit.Compatible.sequence
#check @PhaseTwo.LayerSplit.Compatible.split
#print axioms PhaseTwo.LayerSplit.Compatible.split
#check @PhaseTwo.LayerSplit.independent
#print axioms PhaseTwo.LayerSplit.independent
#check @PhaseTwo.LayerSplit.spanning
#print axioms PhaseTwo.LayerSplit.spanning
#check @PhaseTwo.LayerSplit.family
#print axioms PhaseTwo.LayerSplit.family
#check @PhaseTwo.LayerSplit.weight
#print axioms PhaseTwo.LayerSplit.weight
#check @PhaseTwo.LayerSplit.weight_family
#print axioms PhaseTwo.LayerSplit.weight_family
#check @PhaseTwo.LayerSplit.Marked
#print axioms PhaseTwo.LayerSplit.Marked
#check @PhaseTwo.LayerSplit.Marked.space
#print axioms PhaseTwo.LayerSplit.Marked.space
#check @PhaseTwo.LayerSplit.Marked.labels_iff
#print axioms PhaseTwo.LayerSplit.Marked.labels_iff
#check @PhaseTwo.LayerSplit.Marked.positive
#print axioms PhaseTwo.LayerSplit.Marked.positive
#check @PhaseTwo.LayerSplit.Marked.label_union
#print axioms PhaseTwo.LayerSplit.Marked.label_union
#check @PhaseTwo.LayerSplit.marked
#print axioms PhaseTwo.LayerSplit.marked
#check @PhaseTwo.LayerSplit.presented
#print axioms PhaseTwo.LayerSplit.presented
#check @PhaseTwo.LayerSplit.Aligned
#print axioms PhaseTwo.LayerSplit.Aligned
#check @PhaseTwo.LayerSplit.Aligned.supported_sequence
#print axioms PhaseTwo.LayerSplit.Aligned.supported_sequence
#check @PhaseTwo.LayerSplit.Aligned.orbit_sequence
#print axioms PhaseTwo.LayerSplit.Aligned.orbit_sequence
#check @PhaseTwo.LayerSplit.Aligned.internal
#print axioms PhaseTwo.LayerSplit.Aligned.internal
#check @PhaseTwo.LayerSplit.Aligned.kernel_orbit
#print axioms PhaseTwo.LayerSplit.Aligned.kernel_orbit
#check @PhaseTwo.LayerSplit.Aligned.target_orbit
#print axioms PhaseTwo.LayerSplit.Aligned.target_orbit
#check @PhaseTwo.LayerSplit.ext_target_scalar
#print axioms PhaseTwo.LayerSplit.ext_target_scalar
#check @PhaseTwo.LayerSplit.ext_target
#print axioms PhaseTwo.LayerSplit.ext_target
#check @PhaseTwo.LayerSplit.bar_target_scalar
#print axioms PhaseTwo.LayerSplit.bar_target_scalar
#check @PhaseTwo.LayerSplit.bar_target
#print axioms PhaseTwo.LayerSplit.bar_target
#check @PhaseTwo.LayerSplit.tate_target_scalar
#print axioms PhaseTwo.LayerSplit.tate_target_scalar
#check @PhaseTwo.LayerSplit.tate_target
#print axioms PhaseTwo.LayerSplit.tate_target
#check @PhaseTwo.LayerSplit.countAt
#print axioms PhaseTwo.LayerSplit.countAt
#check @PhaseTwo.LayerSplit.Joint
#print axioms PhaseTwo.LayerSplit.Joint
#check @PhaseTwo.LayerSplit.joint
#print axioms PhaseTwo.LayerSplit.joint
#check @PhaseTwo.LayerSplit.ext_joint
#print axioms PhaseTwo.LayerSplit.ext_joint
#check @PhaseTwo.LayerSplit.bar_joint
#print axioms PhaseTwo.LayerSplit.bar_joint
#check @PhaseTwo.LayerSplit.tate_joint
#print axioms PhaseTwo.LayerSplit.tate_joint
#check @PhaseTwo.LayerSplit.Marked.unique
#print axioms PhaseTwo.LayerSplit.Marked.unique
#check @PhaseTwo.LayerSplit.Marked.nonempty
#print axioms PhaseTwo.LayerSplit.Marked.nonempty
#check @PhaseTwo.LayerSplit.Marked.star_labels
#print axioms PhaseTwo.LayerSplit.Marked.star_labels
#check @PhaseTwo.LayerSplit.Marked.same_labels
#print axioms PhaseTwo.LayerSplit.Marked.same_labels
#check @PhaseTwo.LayerSplit.Marked.hit
#print axioms PhaseTwo.LayerSplit.Marked.hit
#check @PhaseTwo.LayerSplit.Marked.label_unique
#print axioms PhaseTwo.LayerSplit.Marked.label_unique
#check @PhaseTwo.LayerSplit.Marked.match_orbit
#print axioms PhaseTwo.LayerSplit.Marked.match_orbit
#check @PhaseTwo.LayerSplit.Marked.dichotomy
#print axioms PhaseTwo.LayerSplit.Marked.dichotomy
#check @PhaseTwo.LayerSplit.Aligned.kernel_to_source
#print axioms PhaseTwo.LayerSplit.Aligned.kernel_to_source
#check @PhaseTwo.LayerSplit.Aligned.target_to_source
#print axioms PhaseTwo.LayerSplit.Aligned.target_to_source
#check @PhaseTwo.LayerSplit.Aligned.kernel_of
#print axioms PhaseTwo.LayerSplit.Aligned.kernel_of
#check @PhaseTwo.LayerSplit.Aligned.target_of
#print axioms PhaseTwo.LayerSplit.Aligned.target_of
#check @PhaseTwo.LayerSplit.Complete
#print axioms PhaseTwo.LayerSplit.Complete
#check @PhaseTwo.LayerSplit.complete
#print axioms PhaseTwo.LayerSplit.complete
#check @PhaseTwo.LayerSplit.galois
#print axioms PhaseTwo.LayerSplit.galois
