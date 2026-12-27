import PhaseTwo.GroundFiltrationCoefficient
import PhaseTwo.GroundFiltrationForm
import PhaseTwo.GroundFiltrationProjection
import PhaseTwo.GroundFiltrationSize
import PhaseTwo.GroundFiltrationInduced
import PhaseTwo.GroundFiltrationEntry
import PhaseTwo.GroundFiltrationProjected
import PhaseTwo.GroundFiltrationPure
import PhaseTwo.GroundFiltrationCoordinates
import PhaseTwo.GroundFiltrationBlock
import PhaseTwo.GroundFiltrationRows
import PhaseTwo.GroundFiltrationSplit
import PhaseTwo.GroundFiltrationAlgebra
import PhaseTwo.GroundFiltrationPair
import PhaseTwo.GroundFiltrationComparison
import PhaseTwo.GroundFiltrationHeight
import PhaseTwo.GroundFiltrationLayer
import PhaseTwo.GroundFiltrationStep
import PhaseTwo.GroundFiltrationCut
import PhaseTwo.GroundFiltrationRefine
import PhaseTwo.GroundFiltrationGood
import PhaseTwo.GroundFiltrationRefined
import PhaseTwo.GroundFiltrationStable
import PhaseTwo.GroundFiltrationDescent
import PhaseTwo.GroundFiltrationAlong
import PhaseTwo.GroundFiltrationKernels
import PhaseTwo.GroundFiltrationLevi
import PhaseTwo.GroundFiltrationKnown
import PhaseTwo.GroundFiltrationRestricted
import PhaseTwo.GroundFiltrationOrdinary
import PhaseTwo.GroundFiltrationDegree
import PhaseTwo.GroundFiltrationSource
import PhaseTwo.GroundFiltrationAppend
import PhaseTwo.GroundFiltrationGraded
import PhaseTwo.GroundFiltrationSumData
import PhaseTwo.GroundFiltrationCohomology
import PhaseTwo.GroundFiltrationFull
import PhaseTwo.GroundFiltrationRational
import PhaseTwo.GroundFiltrationDirect

open PhaseTwo.GroundFiltration

#check @PhaseTwo.GroundFiltration.scalar_slice
#print axioms PhaseTwo.GroundFiltration.scalar_slice
#check @PhaseTwo.GroundFiltration.scalar_ext
#print axioms PhaseTwo.GroundFiltration.scalar_ext
#check @PhaseTwo.GroundFiltration.pulled
#print axioms PhaseTwo.GroundFiltration.pulled
#check @PhaseTwo.GroundFiltration.pulled_point
#print axioms PhaseTwo.GroundFiltration.pulled_point
#check @PhaseTwo.GroundFiltration.operator
#print axioms PhaseTwo.GroundFiltration.operator
#check @PhaseTwo.GroundFiltration.operator_apply
#print axioms PhaseTwo.GroundFiltration.operator_apply
#check @PhaseTwo.GroundFiltration.operator_scalar
#print axioms PhaseTwo.GroundFiltration.operator_scalar
#check @PhaseTwo.GroundFiltration.Form
#print axioms PhaseTwo.GroundFiltration.Form
#check @PhaseTwo.GroundFiltration.read
#print axioms PhaseTwo.GroundFiltration.read
#check @PhaseTwo.GroundFiltration.read_single
#print axioms PhaseTwo.GroundFiltration.read_single
#check @PhaseTwo.GroundFiltration.project
#print axioms PhaseTwo.GroundFiltration.project
#check @PhaseTwo.GroundFiltration.Form.torus
#print axioms PhaseTwo.GroundFiltration.Form.torus
#check @PhaseTwo.GroundFiltration.Form.coefficient
#print axioms PhaseTwo.GroundFiltration.Form.coefficient
#check @PhaseTwo.GroundFiltration.Form.weight_project
#print axioms PhaseTwo.GroundFiltration.Form.weight_project
#check @PhaseTwo.GroundFiltration.Form.project_eq
#print axioms PhaseTwo.GroundFiltration.Form.project_eq
#check @PhaseTwo.GroundFiltration.Form.project_ground
#print axioms PhaseTwo.GroundFiltration.Form.project_ground
#check @PhaseTwo.GroundFiltration.square_bound
#print axioms PhaseTwo.GroundFiltration.square_bound
#check @PhaseTwo.GroundFiltration.Form.smul_symm
#print axioms PhaseTwo.GroundFiltration.Form.smul_symm
#check @PhaseTwo.GroundFiltration.Form.finite_rank
#print axioms PhaseTwo.GroundFiltration.Form.finite_rank
#check @PhaseTwo.GroundFiltration.values
#print axioms PhaseTwo.GroundFiltration.values
#check @PhaseTwo.GroundFiltration.values_square
#print axioms PhaseTwo.GroundFiltration.values_square
#check @PhaseTwo.GroundFiltration.induced_size
#print axioms PhaseTwo.GroundFiltration.induced_size
#check @PhaseTwo.GroundFiltration.entry
#print axioms PhaseTwo.GroundFiltration.entry
#check @PhaseTwo.GroundFiltration.entry_test
#print axioms PhaseTwo.GroundFiltration.entry_test
#check @PhaseTwo.GroundFiltration.scalar_comp
#print axioms PhaseTwo.GroundFiltration.scalar_comp
#check @PhaseTwo.GroundFiltration.Form.entry_value
#print axioms PhaseTwo.GroundFiltration.Form.entry_value
#check @PhaseTwo.GroundFiltration.Form.entry_mem
#print axioms PhaseTwo.GroundFiltration.Form.entry_mem
#check @PhaseTwo.GroundFiltration.Form.image_member
#print axioms PhaseTwo.GroundFiltration.Form.image_member
#check @PhaseTwo.GroundFiltration.Form.image_size
#print axioms PhaseTwo.GroundFiltration.Form.image_size
#check @PhaseTwo.GroundFiltration.PureLayer
#print axioms PhaseTwo.GroundFiltration.PureLayer
#check @PhaseTwo.GroundFiltration.PureLayer.top
#print axioms PhaseTwo.GroundFiltration.PureLayer.top
#check @PhaseTwo.GroundFiltration.PureLayer.label
#print axioms PhaseTwo.GroundFiltration.PureLayer.label
#check @PhaseTwo.GroundFiltration.PureLayer.detect
#print axioms PhaseTwo.GroundFiltration.PureLayer.detect
#check @PhaseTwo.GroundFiltration.PureLayer.labels
#print axioms PhaseTwo.GroundFiltration.PureLayer.labels
#check @PhaseTwo.GroundFiltration.retract
#print axioms PhaseTwo.GroundFiltration.retract
#check @PhaseTwo.GroundFiltration.retract_val
#print axioms PhaseTwo.GroundFiltration.retract_val
#check @PhaseTwo.GroundFiltration.coordinate
#print axioms PhaseTwo.GroundFiltration.coordinate
#check @PhaseTwo.GroundFiltration.expand_functional
#print axioms PhaseTwo.GroundFiltration.expand_functional
#check @PhaseTwo.GroundFiltration.inverseFunctional
#print axioms PhaseTwo.GroundFiltration.inverseFunctional
#check @PhaseTwo.GroundFiltration.inverse_zero
#print axioms PhaseTwo.GroundFiltration.inverse_zero
#check @PhaseTwo.GroundFiltration.Index
#print axioms PhaseTwo.GroundFiltration.Index
#check @PhaseTwo.GroundFiltration.Block
#print axioms PhaseTwo.GroundFiltration.Block
#check @PhaseTwo.GroundFiltration.component
#print axioms PhaseTwo.GroundFiltration.component
#check @PhaseTwo.GroundFiltration.Split
#print axioms PhaseTwo.GroundFiltration.Split
#check @PhaseTwo.GroundFiltration.block_size
#print axioms PhaseTwo.GroundFiltration.block_size
#check @PhaseTwo.GroundFiltration.numbered
#print axioms PhaseTwo.GroundFiltration.numbered
#check @PhaseTwo.GroundFiltration.Form.detect
#print axioms PhaseTwo.GroundFiltration.Form.detect
#check @PhaseTwo.GroundFiltration.Form.split
#print axioms PhaseTwo.GroundFiltration.Form.split
#check @PhaseTwo.GroundFiltration.onTest_scalar
#print axioms PhaseTwo.GroundFiltration.onTest_scalar
#check @PhaseTwo.GroundFiltration.algebraForm
#print axioms PhaseTwo.GroundFiltration.algebraForm
#check @PhaseTwo.GroundFiltration.OnPiece
#print axioms PhaseTwo.GroundFiltration.OnPiece
#check @PhaseTwo.GroundFiltration.OnPiece.act_level
#print axioms PhaseTwo.GroundFiltration.OnPiece.act_level
#check @PhaseTwo.GroundFiltration.OnPiece.form
#print axioms PhaseTwo.GroundFiltration.OnPiece.form
#check @PhaseTwo.GroundFiltration.compare_piece
#print axioms PhaseTwo.GroundFiltration.compare_piece
#check @PhaseTwo.GroundFiltration.pure_piece
#print axioms PhaseTwo.GroundFiltration.pure_piece
#check @PhaseTwo.GroundFiltration.quotient_data
#print axioms PhaseTwo.GroundFiltration.quotient_data
#check @PhaseTwo.GroundFiltration.layer_split
#print axioms PhaseTwo.GroundFiltration.layer_split
#check @PhaseTwo.GroundFiltration.Factor
#print axioms PhaseTwo.GroundFiltration.Factor
#check @PhaseTwo.GroundFiltration.Factor.inside
#print axioms PhaseTwo.GroundFiltration.Factor.inside
#check @PhaseTwo.GroundFiltration.Factor.target
#print axioms PhaseTwo.GroundFiltration.Factor.target
#check @PhaseTwo.GroundFiltration.Factor.rational
#print axioms PhaseTwo.GroundFiltration.Factor.rational
#check @PhaseTwo.GroundFiltration.Link
#print axioms PhaseTwo.GroundFiltration.Link
#check @PhaseTwo.GroundFiltration.Series
#print axioms PhaseTwo.GroundFiltration.Series
#check @PhaseTwo.GroundFiltration.Series.trans
#print axioms PhaseTwo.GroundFiltration.Series.trans
#check @PhaseTwo.GroundFiltration.Split.rows
#print axioms PhaseTwo.GroundFiltration.Split.rows
#check @PhaseTwo.GroundFiltration.Split.rows_onto
#print axioms PhaseTwo.GroundFiltration.Split.rows_onto
#check @PhaseTwo.GroundFiltration.Split.rows_zero
#print axioms PhaseTwo.GroundFiltration.Split.rows_zero
#check @PhaseTwo.GroundFiltration.Split.rows_action
#print axioms PhaseTwo.GroundFiltration.Split.rows_action
#check @PhaseTwo.GroundFiltration.Split.cut
#print axioms PhaseTwo.GroundFiltration.Split.cut
#check @PhaseTwo.GroundFiltration.Split.cut_le
#print axioms PhaseTwo.GroundFiltration.Split.cut_le
#check @PhaseTwo.GroundFiltration.Split.cut_mono
#print axioms PhaseTwo.GroundFiltration.Split.cut_mono
#check @PhaseTwo.GroundFiltration.Split.cut_empty
#print axioms PhaseTwo.GroundFiltration.Split.cut_empty
#check @PhaseTwo.GroundFiltration.Split.cut_all
#print axioms PhaseTwo.GroundFiltration.Split.cut_all
#check @PhaseTwo.GroundFiltration.Split.cut_stable
#print axioms PhaseTwo.GroundFiltration.Split.cut_stable
#check @PhaseTwo.GroundFiltration.Split.next
#print axioms PhaseTwo.GroundFiltration.Split.next
#check @PhaseTwo.GroundFiltration.Split.series
#print axioms PhaseTwo.GroundFiltration.Split.series
#check @PhaseTwo.GroundFiltration.Filtration
#print axioms PhaseTwo.GroundFiltration.Filtration
#check @PhaseTwo.GroundFiltration.Good
#print axioms PhaseTwo.GroundFiltration.Good
#check @PhaseTwo.GroundFiltration.Series.bounded
#print axioms PhaseTwo.GroundFiltration.Series.bounded
#check @PhaseTwo.GroundFiltration.stable_bot
#print axioms PhaseTwo.GroundFiltration.stable_bot
#check @PhaseTwo.GroundFiltration.join
#print axioms PhaseTwo.GroundFiltration.join
#check @PhaseTwo.GroundFiltration.Filtration.finished
#print axioms PhaseTwo.GroundFiltration.Filtration.finished
#check @PhaseTwo.GroundFiltration.Filtration.series
#print axioms PhaseTwo.GroundFiltration.Filtration.series
#check @PhaseTwo.GroundFiltration.Refined
#print axioms PhaseTwo.GroundFiltration.Refined
#check @PhaseTwo.GroundFiltration.Refined.series
#print axioms PhaseTwo.GroundFiltration.Refined.series
#check @PhaseTwo.GroundFiltration.refine_layers
#print axioms PhaseTwo.GroundFiltration.refine_layers
#check @PhaseTwo.GroundFiltration.scalar_zero
#print axioms PhaseTwo.GroundFiltration.scalar_zero
#check @PhaseTwo.GroundFiltration.Form.stable
#print axioms PhaseTwo.GroundFiltration.Form.stable
#check @PhaseTwo.GroundFiltration.form_mem
#print axioms PhaseTwo.GroundFiltration.form_mem
#check @PhaseTwo.GroundFiltration.stable
#print axioms PhaseTwo.GroundFiltration.stable
#check @PhaseTwo.GroundFiltration.negative
#print axioms PhaseTwo.GroundFiltration.negative
#check @PhaseTwo.GroundFiltration.finite_descent
#print axioms PhaseTwo.GroundFiltration.finite_descent
#check @PhaseTwo.GroundFiltration.along
#print axioms PhaseTwo.GroundFiltration.along
#check @PhaseTwo.GroundFiltration.along_ordinary
#print axioms PhaseTwo.GroundFiltration.along_ordinary
#check @PhaseTwo.GroundFiltration.along_descent
#print axioms PhaseTwo.GroundFiltration.along_descent
#check @PhaseTwo.GroundFiltration.extGeo
#print axioms PhaseTwo.GroundFiltration.extGeo
#check @PhaseTwo.GroundFiltration.extKernel
#print axioms PhaseTwo.GroundFiltration.extKernel
#check @PhaseTwo.GroundFiltration.extKernel_base
#print axioms PhaseTwo.GroundFiltration.extKernel_base
#check @PhaseTwo.GroundFiltration.barGeo
#print axioms PhaseTwo.GroundFiltration.barGeo
#check @PhaseTwo.GroundFiltration.barKernel
#print axioms PhaseTwo.GroundFiltration.barKernel
#check @PhaseTwo.GroundFiltration.barKernel_base
#print axioms PhaseTwo.GroundFiltration.barKernel_base
#check @PhaseTwo.GroundFiltration.tateGeo
#print axioms PhaseTwo.GroundFiltration.tateGeo
#check @PhaseTwo.GroundFiltration.tateKernel
#print axioms PhaseTwo.GroundFiltration.tateKernel
#check @PhaseTwo.GroundFiltration.tateKernel_base
#print axioms PhaseTwo.GroundFiltration.tateKernel_base
#check @PhaseTwo.GroundFiltration.ext_kernel
#print axioms PhaseTwo.GroundFiltration.ext_kernel
#check @PhaseTwo.GroundFiltration.bar_kernel
#print axioms PhaseTwo.GroundFiltration.bar_kernel
#check @PhaseTwo.GroundFiltration.tate_kernel
#print axioms PhaseTwo.GroundFiltration.tate_kernel
#check @PhaseTwo.GroundFiltration.Known
#print axioms PhaseTwo.GroundFiltration.Known
#check @PhaseTwo.GroundFiltration.Known.preimage
#print axioms PhaseTwo.GroundFiltration.Known.preimage
#check @PhaseTwo.GroundFiltration.bar_preimage
#print axioms PhaseTwo.GroundFiltration.bar_preimage
#check @PhaseTwo.GroundFiltration.ext_known
#print axioms PhaseTwo.GroundFiltration.ext_known
#check @PhaseTwo.GroundFiltration.tate_known
#print axioms PhaseTwo.GroundFiltration.tate_known
#check @PhaseTwo.GroundFiltration.bar_known
#print axioms PhaseTwo.GroundFiltration.bar_known
#check @PhaseTwo.GroundFiltration.ext_restricted
#print axioms PhaseTwo.GroundFiltration.ext_restricted
#check @PhaseTwo.GroundFiltration.tate_restricted
#print axioms PhaseTwo.GroundFiltration.tate_restricted
#check @PhaseTwo.GroundFiltration.bar_restricted
#print axioms PhaseTwo.GroundFiltration.bar_restricted
#check @PhaseTwo.GroundFiltration.cut_descent
#print axioms PhaseTwo.GroundFiltration.cut_descent
#check @PhaseTwo.GroundFiltration.ext_piece_base
#print axioms PhaseTwo.GroundFiltration.ext_piece_base
#check @PhaseTwo.GroundFiltration.bar_piece_base
#print axioms PhaseTwo.GroundFiltration.bar_piece_base
#check @PhaseTwo.GroundFiltration.tate_piece_base
#print axioms PhaseTwo.GroundFiltration.tate_piece_base
#check @PhaseTwo.GroundFiltration.ext_degree
#print axioms PhaseTwo.GroundFiltration.ext_degree
#check @PhaseTwo.GroundFiltration.bar_degree
#print axioms PhaseTwo.GroundFiltration.bar_degree
#check @PhaseTwo.GroundFiltration.tate_degree
#print axioms PhaseTwo.GroundFiltration.tate_degree
#check @PhaseTwo.GroundFiltration.ext_source
#print axioms PhaseTwo.GroundFiltration.ext_source
#check @PhaseTwo.GroundFiltration.bar_source
#print axioms PhaseTwo.GroundFiltration.bar_source
#check @PhaseTwo.GroundFiltration.tate_source
#print axioms PhaseTwo.GroundFiltration.tate_source
#check @PhaseTwo.GroundFiltration.stable_sup
#print axioms PhaseTwo.GroundFiltration.stable_sup
#check @PhaseTwo.GroundFiltration.projects
#print axioms PhaseTwo.GroundFiltration.projects
#check @PhaseTwo.GroundFiltration.projected_act
#print axioms PhaseTwo.GroundFiltration.projected_act
#check @PhaseTwo.GroundFiltration.projection_mem
#print axioms PhaseTwo.GroundFiltration.projection_mem
#check @PhaseTwo.GroundFiltration.Factor.append
#print axioms PhaseTwo.GroundFiltration.Factor.append
#check @PhaseTwo.GroundFiltration.Series.append
#print axioms PhaseTwo.GroundFiltration.Series.append
#check @PhaseTwo.GroundFiltration.SumData
#print axioms PhaseTwo.GroundFiltration.SumData
#check @PhaseTwo.GroundFiltration.cutoff
#print axioms PhaseTwo.GroundFiltration.cutoff
#check @PhaseTwo.GroundFiltration.cutoff_zero
#print axioms PhaseTwo.GroundFiltration.cutoff_zero
#check @PhaseTwo.GroundFiltration.cutoff_succ
#print axioms PhaseTwo.GroundFiltration.cutoff_succ
#check @PhaseTwo.GroundFiltration.Through
#print axioms PhaseTwo.GroundFiltration.Through
#check @PhaseTwo.GroundFiltration.Through.good
#print axioms PhaseTwo.GroundFiltration.Through.good
#check @PhaseTwo.GroundFiltration.SumData.join
#print axioms PhaseTwo.GroundFiltration.SumData.join
#check @PhaseTwo.GroundFiltration.collect
#print axioms PhaseTwo.GroundFiltration.collect
#check @PhaseTwo.GroundFiltration.SumData.transport
#print axioms PhaseTwo.GroundFiltration.SumData.transport
#check @PhaseTwo.GroundFiltration.SumData.subspace
#print axioms PhaseTwo.GroundFiltration.SumData.subspace
#check @PhaseTwo.GroundFiltration.extSum
#print axioms PhaseTwo.GroundFiltration.extSum
#check @PhaseTwo.GroundFiltration.extKernelSum
#print axioms PhaseTwo.GroundFiltration.extKernelSum
#check @PhaseTwo.GroundFiltration.bar_mem
#print axioms PhaseTwo.GroundFiltration.bar_mem
#check @PhaseTwo.GroundFiltration.barSum
#print axioms PhaseTwo.GroundFiltration.barSum
#check @PhaseTwo.GroundFiltration.bar_mem_ker
#print axioms PhaseTwo.GroundFiltration.bar_mem_ker
#check @PhaseTwo.GroundFiltration.barKernelSum
#print axioms PhaseTwo.GroundFiltration.barKernelSum
#check @PhaseTwo.GroundFiltration.tate_mem
#print axioms PhaseTwo.GroundFiltration.tate_mem
#check @PhaseTwo.GroundFiltration.tateSum
#print axioms PhaseTwo.GroundFiltration.tateSum
#check @PhaseTwo.GroundFiltration.tate_mem_ker
#print axioms PhaseTwo.GroundFiltration.tate_mem_ker
#check @PhaseTwo.GroundFiltration.tateKernelSum
#print axioms PhaseTwo.GroundFiltration.tateKernelSum
#check @PhaseTwo.GroundFiltration.ext_good
#print axioms PhaseTwo.GroundFiltration.ext_good
#check @PhaseTwo.GroundFiltration.bar_good
#print axioms PhaseTwo.GroundFiltration.bar_good
#check @PhaseTwo.GroundFiltration.tate_good
#print axioms PhaseTwo.GroundFiltration.tate_good
#check @PhaseTwo.GroundFiltration.ext_source_good
#print axioms PhaseTwo.GroundFiltration.ext_source_good
#check @PhaseTwo.GroundFiltration.ext_kernel_good
#print axioms PhaseTwo.GroundFiltration.ext_kernel_good
#check @PhaseTwo.GroundFiltration.bar_source_good
#print axioms PhaseTwo.GroundFiltration.bar_source_good
#check @PhaseTwo.GroundFiltration.bar_kernel_good
#print axioms PhaseTwo.GroundFiltration.bar_kernel_good
#check @PhaseTwo.GroundFiltration.tate_source_good
#print axioms PhaseTwo.GroundFiltration.tate_source_good
#check @PhaseTwo.GroundFiltration.tate_kernel_good
#print axioms PhaseTwo.GroundFiltration.tate_kernel_good
#check @PhaseTwo.GroundFiltration.Split.act_component
#print axioms PhaseTwo.GroundFiltration.Split.act_component
#check @PhaseTwo.GroundFiltration.Split.stable
#print axioms PhaseTwo.GroundFiltration.Split.stable
#check @PhaseTwo.GroundFiltration.Split.representations
#print axioms PhaseTwo.GroundFiltration.Split.representations
#check @PhaseTwo.GroundFiltration.Split.rational
#print axioms PhaseTwo.GroundFiltration.Split.rational
