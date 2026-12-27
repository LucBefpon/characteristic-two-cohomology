import PhaseTwo.LayerChartSpan
import PhaseTwo.LayerChartRank
import PhaseTwo.LayerChartIndex
import PhaseTwo.LayerChartGround
import PhaseTwo.LayerChartLabels
import PhaseTwo.LayerChartIdentification
import PhaseTwo.LayerChartProjection
import PhaseTwo.LayerChartReindex
import PhaseTwo.LayerChartCanonical
import PhaseTwo.LayerChartLevels
import PhaseTwo.LayerChartFull
import PhaseTwo.LayerChartWitness
import PhaseTwo.LayerChartComparison

open PhaseTwo.LayerChart

#check @PhaseTwo.LayerChart.cell_span
#print axioms PhaseTwo.LayerChart.cell_span
#check @PhaseTwo.LayerChart.one_rise
#print axioms PhaseTwo.LayerChart.one_rise
#check @PhaseTwo.LayerChart.geometric
#print axioms PhaseTwo.LayerChart.geometric
#check @PhaseTwo.LayerChart.image_rank
#print axioms PhaseTwo.LayerChart.image_rank
#check @PhaseTwo.LayerChart.rise_rank
#print axioms PhaseTwo.LayerChart.rise_rank
#check @PhaseTwo.LayerChart.induced_size
#print axioms PhaseTwo.LayerChart.induced_size
#check @PhaseTwo.LayerChart.multiplicity_at
#print axioms PhaseTwo.LayerChart.multiplicity_at
#check @PhaseTwo.LayerChart.multiplicity
#print axioms PhaseTwo.LayerChart.multiplicity
#check @PhaseTwo.LayerChart.index
#print axioms PhaseTwo.LayerChart.index
#check @PhaseTwo.LayerChart.index_apply
#print axioms PhaseTwo.LayerChart.index_apply
#check @PhaseTwo.LayerChart.inverse_index
#print axioms PhaseTwo.LayerChart.inverse_index
#check @PhaseTwo.LayerChart.compare
#print axioms PhaseTwo.LayerChart.compare
#check @PhaseTwo.LayerChart.compare_apply
#print axioms PhaseTwo.LayerChart.compare_apply
#check @PhaseTwo.LayerChart.compare_symm
#print axioms PhaseTwo.LayerChart.compare_symm
#check @PhaseTwo.LayerChart.compare_space
#print axioms PhaseTwo.LayerChart.compare_space
#check @PhaseTwo.LayerChart.space_iff
#print axioms PhaseTwo.LayerChart.space_iff
#check @PhaseTwo.LayerChart.compare_self
#print axioms PhaseTwo.LayerChart.compare_self
#check @PhaseTwo.LayerChart.unique
#print axioms PhaseTwo.LayerChart.unique
#check @PhaseTwo.LayerChart.label_image
#print axioms PhaseTwo.LayerChart.label_image
#check @PhaseTwo.LayerChart.count
#print axioms PhaseTwo.LayerChart.count
#check @PhaseTwo.LayerChart.space_and_labels
#print axioms PhaseTwo.LayerChart.space_and_labels
#check @PhaseTwo.LayerChart.Identification
#print axioms PhaseTwo.LayerChart.Identification
#check @PhaseTwo.LayerChart.Identification.symm
#print axioms PhaseTwo.LayerChart.Identification.symm
#check @PhaseTwo.LayerChart.Identification.unique
#print axioms PhaseTwo.LayerChart.Identification.unique
#check @PhaseTwo.LayerChart.Identification.trans
#print axioms PhaseTwo.LayerChart.Identification.trans
#check @PhaseTwo.LayerChart.Identification.part
#print axioms PhaseTwo.LayerChart.Identification.part
#check @PhaseTwo.LayerChart.Identification.cut
#print axioms PhaseTwo.LayerChart.Identification.cut
#check @PhaseTwo.LayerChart.Identification.factor
#print axioms PhaseTwo.LayerChart.Identification.factor
#check @PhaseTwo.LayerChart.rest
#print axioms PhaseTwo.LayerChart.rest
#check @PhaseTwo.LayerChart.complementary
#print axioms PhaseTwo.LayerChart.complementary
#check @PhaseTwo.LayerChart.proj
#print axioms PhaseTwo.LayerChart.proj
#check @PhaseTwo.LayerChart.fixed
#print axioms PhaseTwo.LayerChart.fixed
#check @PhaseTwo.LayerChart.away
#print axioms PhaseTwo.LayerChart.away
#check @PhaseTwo.LayerChart.range
#print axioms PhaseTwo.LayerChart.range
#check @PhaseTwo.LayerChart.idem
#print axioms PhaseTwo.LayerChart.idem
#check @PhaseTwo.LayerChart.end_ext
#print axioms PhaseTwo.LayerChart.end_ext
#check @PhaseTwo.LayerChart.test
#print axioms PhaseTwo.LayerChart.test
#check @PhaseTwo.LayerChart.Identification.projection
#print axioms PhaseTwo.LayerChart.Identification.projection
#check @PhaseTwo.LayerChart.Reindex
#print axioms PhaseTwo.LayerChart.Reindex
#check @PhaseTwo.LayerChart.Reindex.symm
#print axioms PhaseTwo.LayerChart.Reindex.symm
#check @PhaseTwo.LayerChart.Reindex.label
#print axioms PhaseTwo.LayerChart.Reindex.label
#check @PhaseTwo.LayerChart.Reindex.seen
#print axioms PhaseTwo.LayerChart.Reindex.seen
#check @PhaseTwo.LayerChart.Reindex.appears
#print axioms PhaseTwo.LayerChart.Reindex.appears
#check @PhaseTwo.LayerChart.Reindex.step
#print axioms PhaseTwo.LayerChart.Reindex.step
#check @PhaseTwo.LayerChart.Reindex.step_iff
#print axioms PhaseTwo.LayerChart.Reindex.step_iff
#check @PhaseTwo.LayerChart.Reindex.link
#print axioms PhaseTwo.LayerChart.Reindex.link
#check @PhaseTwo.LayerChart.Reindex.move
#print axioms PhaseTwo.LayerChart.Reindex.move
#check @PhaseTwo.LayerChart.Reindex.move_stages
#print axioms PhaseTwo.LayerChart.Reindex.move_stages
#check @PhaseTwo.LayerChart.identification
#print axioms PhaseTwo.LayerChart.identification
#check @PhaseTwo.LayerChart.compare_proj
#print axioms PhaseTwo.LayerChart.compare_proj
#check @PhaseTwo.LayerChart.compare_cut
#print axioms PhaseTwo.LayerChart.compare_cut
#check @PhaseTwo.LayerChart.compare_trans
#print axioms PhaseTwo.LayerChart.compare_trans
#check @PhaseTwo.LayerChart.Displays
#print axioms PhaseTwo.LayerChart.Displays
#check @PhaseTwo.LayerChart.levels
#print axioms PhaseTwo.LayerChart.levels
#check @PhaseTwo.LayerChart.Reindex.step_unique_iff
#print axioms PhaseTwo.LayerChart.Reindex.step_unique_iff
#check @PhaseTwo.LayerChart.Reindex.full
#print axioms PhaseTwo.LayerChart.Reindex.full
#check @PhaseTwo.LayerChart.Witness
#print axioms PhaseTwo.LayerChart.Witness
#check @PhaseTwo.LayerChart.joint_iff
#print axioms PhaseTwo.LayerChart.joint_iff
#check @PhaseTwo.LayerChart.Witness.displays_source
#print axioms PhaseTwo.LayerChart.Witness.displays_source
#check @PhaseTwo.LayerChart.Witness.displays_kernel
#print axioms PhaseTwo.LayerChart.Witness.displays_kernel
#check @PhaseTwo.LayerChart.Witness.displays_target
#print axioms PhaseTwo.LayerChart.Witness.displays_target
#check @PhaseTwo.LayerChart.systems
#print axioms PhaseTwo.LayerChart.systems
#check @PhaseTwo.LayerChart.counts
#print axioms PhaseTwo.LayerChart.counts
