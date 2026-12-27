import PhaseTwo.GroundSequenceEntry
import PhaseTwo.GroundSequenceRetract
import PhaseTwo.GroundSequencePure
import PhaseTwo.GroundSequenceSection
import PhaseTwo.GroundSequenceTest
import PhaseTwo.GroundSequenceModel
import PhaseTwo.GroundSequenceCut
import PhaseTwo.GroundSequenceLayers
import PhaseTwo.GroundSequenceExact
import PhaseTwo.GroundSequenceLevi
import PhaseTwo.GroundSequenceSum
import PhaseTwo.GroundSequencePreimage
import PhaseTwo.GroundSequenceStep
import PhaseTwo.GroundSequenceSeries
import PhaseTwo.GroundSequenceSides
import PhaseTwo.GroundSequenceCommon
import PhaseTwo.GroundSequenceJoin
import PhaseTwo.GroundSequenceHeight
import PhaseTwo.GroundSequenceNegative
import PhaseTwo.GroundSequenceDegree
import PhaseTwo.GroundSequenceSchedule
import PhaseTwo.GroundSequenceAppend
import PhaseTwo.GroundSequenceSweep
import PhaseTwo.GroundSequenceBounds
import PhaseTwo.GroundSequenceGlobal
import PhaseTwo.GroundSequenceFull

open PhaseTwo.GroundSequence

#check @PhaseTwo.GroundSequence.entry_extend
#print axioms PhaseTwo.GroundSequence.entry_extend
#check @PhaseTwo.GroundSequence.retraction
#print axioms PhaseTwo.GroundSequence.retraction
#check @PhaseTwo.GroundSequence.pure_retract
#print axioms PhaseTwo.GroundSequence.pure_retract
#check @PhaseTwo.GroundSequence.SplitExact
#print axioms PhaseTwo.GroundSequence.SplitExact
#check @PhaseTwo.GroundSequence.split_of_retract
#print axioms PhaseTwo.GroundSequence.split_of_retract
#check @PhaseTwo.GroundSequence.SplitExact.test_split
#print axioms PhaseTwo.GroundSequence.SplitExact.test_split
#check @PhaseTwo.GroundSequence.Model
#print axioms PhaseTwo.GroundSequence.Model
#check @PhaseTwo.GroundSequence.Model.split
#print axioms PhaseTwo.GroundSequence.Model.split
#check @PhaseTwo.GroundSequence.Modeled
#print axioms PhaseTwo.GroundSequence.Modeled
#check @PhaseTwo.GroundSequence.cut_model
#print axioms PhaseTwo.GroundSequence.cut_model
#check @PhaseTwo.GroundSequence.SplitLayers
#print axioms PhaseTwo.GroundSequence.SplitLayers
#check @PhaseTwo.GroundSequence.cut_stable
#print axioms PhaseTwo.GroundSequence.cut_stable
#check @PhaseTwo.GroundSequence.split_layers
#print axioms PhaseTwo.GroundSequence.split_layers
#check @PhaseTwo.GroundSequence.split_cut
#print axioms PhaseTwo.GroundSequence.split_cut
#check @PhaseTwo.GroundSequence.ext_split
#print axioms PhaseTwo.GroundSequence.ext_split
#check @PhaseTwo.GroundSequence.bar_split
#print axioms PhaseTwo.GroundSequence.bar_split
#check @PhaseTwo.GroundSequence.tate_split
#print axioms PhaseTwo.GroundSequence.tate_split
#check @PhaseTwo.GroundSequence.extend_vanishing
#print axioms PhaseTwo.GroundSequence.extend_vanishing
#check @PhaseTwo.GroundSequence.factor_sum
#print axioms PhaseTwo.GroundSequence.factor_sum
#check @PhaseTwo.GroundSequence.above
#print axioms PhaseTwo.GroundSequence.above
#check @PhaseTwo.GroundSequence.above_image
#print axioms PhaseTwo.GroundSequence.above_image
#check @PhaseTwo.GroundSequence.above_ker
#print axioms PhaseTwo.GroundSequence.above_ker
#check @PhaseTwo.GroundSequence.above_stable
#print axioms PhaseTwo.GroundSequence.above_stable
#check @PhaseTwo.GroundSequence.factor_above
#print axioms PhaseTwo.GroundSequence.factor_above
#check @PhaseTwo.GroundSequence.Step
#print axioms PhaseTwo.GroundSequence.Step
#check @PhaseTwo.GroundSequence.Steps
#print axioms PhaseTwo.GroundSequence.Steps
#check @PhaseTwo.GroundSequence.Steps.trans
#print axioms PhaseTwo.GroundSequence.Steps.trans
#check @PhaseTwo.GroundSequence.link_le
#print axioms PhaseTwo.GroundSequence.link_le
#check @PhaseTwo.GroundSequence.sum_image
#print axioms PhaseTwo.GroundSequence.sum_image
#check @PhaseTwo.GroundSequence.sum_ker
#print axioms PhaseTwo.GroundSequence.sum_ker
#check @PhaseTwo.GroundSequence.above_eq
#print axioms PhaseTwo.GroundSequence.above_eq
#check @PhaseTwo.GroundSequence.left_series
#print axioms PhaseTwo.GroundSequence.left_series
#check @PhaseTwo.GroundSequence.right_series
#print axioms PhaseTwo.GroundSequence.right_series
#check @PhaseTwo.GroundSequence.splice
#print axioms PhaseTwo.GroundSequence.splice
#check @PhaseTwo.GroundSequence.Step.left
#print axioms PhaseTwo.GroundSequence.Step.left
#check @PhaseTwo.GroundSequence.Step.right
#print axioms PhaseTwo.GroundSequence.Step.right
#check @PhaseTwo.GroundSequence.Step.source
#print axioms PhaseTwo.GroundSequence.Step.source
#check @PhaseTwo.GroundSequence.Step.exact
#print axioms PhaseTwo.GroundSequence.Step.exact
#check @PhaseTwo.GroundSequence.Common
#print axioms PhaseTwo.GroundSequence.Common
#check @PhaseTwo.GroundSequence.Prunes
#print axioms PhaseTwo.GroundSequence.Prunes
#check @PhaseTwo.GroundSequence.prune
#print axioms PhaseTwo.GroundSequence.prune
#check @PhaseTwo.GroundSequence.Common.kernel
#print axioms PhaseTwo.GroundSequence.Common.kernel
#check @PhaseTwo.GroundSequence.Common.image
#print axioms PhaseTwo.GroundSequence.Common.image
#check @PhaseTwo.GroundSequence.Common.rational
#print axioms PhaseTwo.GroundSequence.Common.rational
#check @PhaseTwo.GroundSequence.common_of_steps
#print axioms PhaseTwo.GroundSequence.common_of_steps
#check @PhaseTwo.GroundSequence.Steps.bounded
#print axioms PhaseTwo.GroundSequence.Steps.bounded
#check @PhaseTwo.GroundSequence.join
#print axioms PhaseTwo.GroundSequence.join
#check @PhaseTwo.GroundSequence.layer_series
#print axioms PhaseTwo.GroundSequence.layer_series
#check @PhaseTwo.GroundSequence.Joint
#print axioms PhaseTwo.GroundSequence.Joint
#check @PhaseTwo.GroundSequence.joint
#print axioms PhaseTwo.GroundSequence.joint
#check @PhaseTwo.GroundSequence.half_negative
#print axioms PhaseTwo.GroundSequence.half_negative
#check @PhaseTwo.GroundSequence.ext_joint
#print axioms PhaseTwo.GroundSequence.ext_joint
#check @PhaseTwo.GroundSequence.bar_joint
#print axioms PhaseTwo.GroundSequence.bar_joint
#check @PhaseTwo.GroundSequence.tate_joint
#print axioms PhaseTwo.GroundSequence.tate_joint
#check @PhaseTwo.GroundSequence.schedule
#print axioms PhaseTwo.GroundSequence.schedule
#check @PhaseTwo.GroundSequence.ker_sup
#print axioms PhaseTwo.GroundSequence.ker_sup
#check @PhaseTwo.GroundSequence.Step.append
#print axioms PhaseTwo.GroundSequence.Step.append
#check @PhaseTwo.GroundSequence.sweep
#print axioms PhaseTwo.GroundSequence.sweep
#check @PhaseTwo.GroundSequence.cutoff_separate
#print axioms PhaseTwo.GroundSequence.cutoff_separate
#check @PhaseTwo.GroundSequence.cutoff_image
#print axioms PhaseTwo.GroundSequence.cutoff_image
#check @PhaseTwo.GroundSequence.cutoff_exhaustive
#print axioms PhaseTwo.GroundSequence.cutoff_exhaustive
#check @PhaseTwo.GroundSequence.cutoff_stable
#print axioms PhaseTwo.GroundSequence.cutoff_stable
#check @PhaseTwo.GroundSequence.Full
#print axioms PhaseTwo.GroundSequence.Full
#check @PhaseTwo.GroundSequence.merge
#print axioms PhaseTwo.GroundSequence.merge
#check @PhaseTwo.GroundSequence.ext_full
#print axioms PhaseTwo.GroundSequence.ext_full
#check @PhaseTwo.GroundSequence.bar_full
#print axioms PhaseTwo.GroundSequence.bar_full
#check @PhaseTwo.GroundSequence.tate_full
#print axioms PhaseTwo.GroundSequence.tate_full
