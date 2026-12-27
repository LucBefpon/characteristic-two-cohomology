import PhaseTwo.IsotypicColumns
import PhaseTwo.IsotypicCoordinates
import PhaseTwo.IsotypicCenter
import PhaseTwo.IsotypicProjector
import PhaseTwo.IsotypicChange
import PhaseTwo.IsotypicModel
import PhaseTwo.IsotypicSystem
import PhaseTwo.IsotypicGround
import PhaseTwo.IsotypicSupport
import PhaseTwo.IsotypicSplit
import PhaseTwo.IsotypicGrouped
import PhaseTwo.IsotypicAlong
import PhaseTwo.IsotypicPair
import PhaseTwo.IsotypicCorner
import PhaseTwo.IsotypicEntries
import PhaseTwo.IsotypicMatrix
import PhaseTwo.IsotypicMove
import PhaseTwo.IsotypicMultiplicity
import PhaseTwo.IsotypicLayer
import PhaseTwo.IsotypicFiltered
import PhaseTwo.IsotypicExt
import PhaseTwo.IsotypicBar
import PhaseTwo.IsotypicTate
import PhaseTwo.IsotypicOrbit
import PhaseTwo.IsotypicOrbitAction
import PhaseTwo.IsotypicOrbitTest
import PhaseTwo.IsotypicCell
import PhaseTwo.IsotypicRank
import PhaseTwo.IsotypicAll
import PhaseTwo.IsotypicGalois

open PhaseTwo.Isotypic

#check @PhaseTwo.Isotypic.Columns
#print axioms PhaseTwo.Isotypic.Columns
#check @PhaseTwo.Isotypic.Rows
#print axioms PhaseTwo.Isotypic.Rows
#check @PhaseTwo.Isotypic.Rows.read
#print axioms PhaseTwo.Isotypic.Rows.read
#check @PhaseTwo.Isotypic.Rows.put
#print axioms PhaseTwo.Isotypic.Rows.put
#check @PhaseTwo.Isotypic.Rows.read_apply
#print axioms PhaseTwo.Isotypic.Rows.read_apply
#check @PhaseTwo.Isotypic.Rows.put_apply
#print axioms PhaseTwo.Isotypic.Rows.put_apply
#check @PhaseTwo.Isotypic.Rows.read_put
#print axioms PhaseTwo.Isotypic.Rows.read_put
#check @PhaseTwo.Isotypic.Rows.read_other
#print axioms PhaseTwo.Isotypic.Rows.read_other
#check @PhaseTwo.Isotypic.Rows.read_ne
#print axioms PhaseTwo.Isotypic.Rows.read_ne
#check @PhaseTwo.Isotypic.Rows.ext
#print axioms PhaseTwo.Isotypic.Rows.ext
#check @PhaseTwo.Isotypic.Rows.read_action
#print axioms PhaseTwo.Isotypic.Rows.read_action
#check @PhaseTwo.Isotypic.Rows.put_action
#print axioms PhaseTwo.Isotypic.Rows.put_action
#check @PhaseTwo.Isotypic.Rows.row
#print axioms PhaseTwo.Isotypic.Rows.row
#check @PhaseTwo.Isotypic.Rows.row_apply
#print axioms PhaseTwo.Isotypic.Rows.row_apply
#check @PhaseTwo.Isotypic.Rows.read_row
#print axioms PhaseTwo.Isotypic.Rows.read_row
#check @PhaseTwo.Isotypic.Rows.read_away
#print axioms PhaseTwo.Isotypic.Rows.read_away
#check @PhaseTwo.Isotypic.Rows.row_sum
#print axioms PhaseTwo.Isotypic.Rows.row_sum
#check @PhaseTwo.Isotypic.Rows.total
#print axioms PhaseTwo.Isotypic.Rows.total
#check @PhaseTwo.Isotypic.Rows.hom
#print axioms PhaseTwo.Isotypic.Rows.hom
#check @PhaseTwo.Isotypic.Rows.entry_zero
#print axioms PhaseTwo.Isotypic.Rows.entry_zero
#check @PhaseTwo.Isotypic.Rows.row_zero
#print axioms PhaseTwo.Isotypic.Rows.row_zero
#check @PhaseTwo.Isotypic.Rows.row_central
#print axioms PhaseTwo.Isotypic.Rows.row_central
#check @PhaseTwo.Isotypic.Rows.matrix_rational
#print axioms PhaseTwo.Isotypic.Rows.matrix_rational
#check @PhaseTwo.Isotypic.Rows.row_scalar
#print axioms PhaseTwo.Isotypic.Rows.row_scalar
#check @PhaseTwo.Isotypic.Rows.row_idem
#print axioms PhaseTwo.Isotypic.Rows.row_idem
#check @PhaseTwo.Isotypic.Rows.row_orth
#print axioms PhaseTwo.Isotypic.Rows.row_orth
#check @PhaseTwo.Isotypic.Rows.row_nonzero
#print axioms PhaseTwo.Isotypic.Rows.row_nonzero
#check @PhaseTwo.Isotypic.Rows.row_separate
#print axioms PhaseTwo.Isotypic.Rows.row_separate
#check @PhaseTwo.Isotypic.Rows.row_rational
#print axioms PhaseTwo.Isotypic.Rows.row_rational
#check @PhaseTwo.Isotypic.Rows.row_eq_zero
#print axioms PhaseTwo.Isotypic.Rows.row_eq_zero
#check @PhaseTwo.Isotypic.Rows.columns
#print axioms PhaseTwo.Isotypic.Rows.columns
#check @PhaseTwo.Isotypic.Change
#print axioms PhaseTwo.Isotypic.Change
#check @PhaseTwo.Isotypic.lifted_slice
#print axioms PhaseTwo.Isotypic.lifted_slice
#check @PhaseTwo.Isotypic.transported_slice
#print axioms PhaseTwo.Isotypic.transported_slice
#check @PhaseTwo.Isotypic.lifted_separate
#print axioms PhaseTwo.Isotypic.lifted_separate
#check @PhaseTwo.Isotypic.rational_iff
#print axioms PhaseTwo.Isotypic.rational_iff
#check @PhaseTwo.Isotypic.Change.action
#print axioms PhaseTwo.Isotypic.Change.action
#check @PhaseTwo.Isotypic.Change.model
#print axioms PhaseTwo.Isotypic.Change.model
#check @PhaseTwo.Isotypic.Change.model_tmul
#print axioms PhaseTwo.Isotypic.Change.model_tmul
#check @PhaseTwo.Isotypic.Change.model_action
#print axioms PhaseTwo.Isotypic.Change.model_action
#check @PhaseTwo.Isotypic.Change.model_conj
#print axioms PhaseTwo.Isotypic.Change.model_conj
#check @PhaseTwo.Isotypic.Change.transform
#print axioms PhaseTwo.Isotypic.Change.transform
#check @PhaseTwo.Isotypic.Change.transform_one
#print axioms PhaseTwo.Isotypic.Change.transform_one
#check @PhaseTwo.Isotypic.Change.transform_mul
#print axioms PhaseTwo.Isotypic.Change.transform_mul
#check @PhaseTwo.Isotypic.Change.transform_comp
#print axioms PhaseTwo.Isotypic.Change.transform_comp
#check @PhaseTwo.Isotypic.Change.transform_commute
#print axioms PhaseTwo.Isotypic.Change.transform_commute
#check @PhaseTwo.Isotypic.Change.transform_action
#print axioms PhaseTwo.Isotypic.Change.transform_action
#check @PhaseTwo.Isotypic.Change.transform_rational
#print axioms PhaseTwo.Isotypic.Change.transform_rational
#check @PhaseTwo.Isotypic.Change.transform_central
#print axioms PhaseTwo.Isotypic.Change.transform_central
#check @PhaseTwo.Isotypic.Change.projector
#print axioms PhaseTwo.Isotypic.Change.projector
#check @PhaseTwo.Isotypic.Change.projector_apply
#print axioms PhaseTwo.Isotypic.Change.projector_apply
#check @PhaseTwo.Isotypic.Change.projector_central
#print axioms PhaseTwo.Isotypic.Change.projector_central
#check @PhaseTwo.Isotypic.Change.system
#print axioms PhaseTwo.Isotypic.Change.system
#check @PhaseTwo.Isotypic.Change.system_apply
#print axioms PhaseTwo.Isotypic.Change.system_apply
#check @PhaseTwo.Isotypic.Change.system_zero
#print axioms PhaseTwo.Isotypic.Change.system_zero
#check @PhaseTwo.Isotypic.Change.system_action
#print axioms PhaseTwo.Isotypic.Change.system_action
#check @PhaseTwo.Isotypic.Change.proj
#print axioms PhaseTwo.Isotypic.Change.proj
#check @PhaseTwo.Isotypic.Change.proj_idem
#print axioms PhaseTwo.Isotypic.Change.proj_idem
#check @PhaseTwo.Isotypic.Change.proj_orth
#print axioms PhaseTwo.Isotypic.Change.proj_orth
#check @PhaseTwo.Isotypic.Change.proj_separate
#print axioms PhaseTwo.Isotypic.Change.proj_separate
#check @PhaseTwo.Isotypic.Change.finite_orbits
#print axioms PhaseTwo.Isotypic.Change.finite_orbits
#check @PhaseTwo.Isotypic.Change.space
#print axioms PhaseTwo.Isotypic.Change.space
#check @PhaseTwo.Isotypic.Change.space_ne
#print axioms PhaseTwo.Isotypic.Change.space_ne
#check @PhaseTwo.Isotypic.Change.spaces
#print axioms PhaseTwo.Isotypic.Change.spaces
#check @PhaseTwo.Isotypic.Change.proj_action
#print axioms PhaseTwo.Isotypic.Change.proj_action
#check @PhaseTwo.Isotypic.Change.proj_rational
#print axioms PhaseTwo.Isotypic.Change.proj_rational
#check @PhaseTwo.Isotypic.Change.space_stable
#print axioms PhaseTwo.Isotypic.Change.space_stable
#check @PhaseTwo.Isotypic.Change.projection_support
#print axioms PhaseTwo.Isotypic.Change.projection_support
#check @PhaseTwo.Isotypic.Change.proj_base
#print axioms PhaseTwo.Isotypic.Change.proj_base
#check @PhaseTwo.Isotypic.Change.mem_space
#print axioms PhaseTwo.Isotypic.Change.mem_space
#check @PhaseTwo.Isotypic.Change.space_support
#print axioms PhaseTwo.Isotypic.Change.space_support
#check @PhaseTwo.Isotypic.Change.base_permute
#print axioms PhaseTwo.Isotypic.Change.base_permute
#check @PhaseTwo.Isotypic.Change.move_zero
#print axioms PhaseTwo.Isotypic.Change.move_zero
#check @PhaseTwo.Isotypic.regroup
#print axioms PhaseTwo.Isotypic.regroup
#check @PhaseTwo.Isotypic.label_act
#print axioms PhaseTwo.Isotypic.label_act
#check @PhaseTwo.Isotypic.labelRep
#print axioms PhaseTwo.Isotypic.labelRep
#check @PhaseTwo.Isotypic.label_test
#print axioms PhaseTwo.Isotypic.label_test
#check @PhaseTwo.Isotypic.regroup_action
#print axioms PhaseTwo.Isotypic.regroup_action
#check @PhaseTwo.Isotypic.splitRows
#print axioms PhaseTwo.Isotypic.splitRows
#check @PhaseTwo.Isotypic.split_zero
#print axioms PhaseTwo.Isotypic.split_zero
#check @PhaseTwo.Isotypic.Grouped
#print axioms PhaseTwo.Isotypic.Grouped
#check @PhaseTwo.Isotypic.Change.decomposition
#print axioms PhaseTwo.Isotypic.Change.decomposition
#check @PhaseTwo.Isotypic.grouped
#print axioms PhaseTwo.Isotypic.grouped
#check @PhaseTwo.Isotypic.grouped_exists
#print axioms PhaseTwo.Isotypic.grouped_exists
#check @PhaseTwo.Isotypic.factor_along
#print axioms PhaseTwo.Isotypic.factor_along
#check @PhaseTwo.Isotypic.changed_along
#print axioms PhaseTwo.Isotypic.changed_along
#check @PhaseTwo.Isotypic.level_transport
#print axioms PhaseTwo.Isotypic.level_transport
#check @PhaseTwo.Isotypic.piece_transport
#print axioms PhaseTwo.Isotypic.piece_transport
#check @PhaseTwo.Isotypic.Columns.corner
#print axioms PhaseTwo.Isotypic.Columns.corner
#check @PhaseTwo.Isotypic.Columns.mem_corner
#print axioms PhaseTwo.Isotypic.Columns.mem_corner
#check @PhaseTwo.Isotypic.Columns.corner_left
#print axioms PhaseTwo.Isotypic.Columns.corner_left
#check @PhaseTwo.Isotypic.Rows.matrix
#print axioms PhaseTwo.Isotypic.Rows.matrix
#check @PhaseTwo.Isotypic.Rows.matrix_apply
#print axioms PhaseTwo.Isotypic.Rows.matrix_apply
#check @PhaseTwo.Isotypic.Rows.matrix_entry
#print axioms PhaseTwo.Isotypic.Rows.matrix_entry
#check @PhaseTwo.Isotypic.Rows.matrix_injective
#print axioms PhaseTwo.Isotypic.Rows.matrix_injective
#check @PhaseTwo.Isotypic.Rows.elementary
#print axioms PhaseTwo.Isotypic.Rows.elementary
#check @PhaseTwo.Isotypic.Rows.matrix_elementary
#print axioms PhaseTwo.Isotypic.Rows.matrix_elementary
#check @PhaseTwo.Isotypic.Rows.matrix_surjective
#print axioms PhaseTwo.Isotypic.Rows.matrix_surjective
#check @PhaseTwo.Isotypic.Rows.corner_equiv
#print axioms PhaseTwo.Isotypic.Rows.corner_equiv
#check @PhaseTwo.Isotypic.Rows.corner_finrank
#print axioms PhaseTwo.Isotypic.Rows.corner_finrank
#check @PhaseTwo.Isotypic.Change.transform_projector
#print axioms PhaseTwo.Isotypic.Change.transform_projector
#check @PhaseTwo.Isotypic.Change.transform_corner
#print axioms PhaseTwo.Isotypic.Change.transform_corner
#check @PhaseTwo.Isotypic.Change.transform_back
#print axioms PhaseTwo.Isotypic.Change.transform_back
#check @PhaseTwo.Isotypic.Change.moveCorner
#print axioms PhaseTwo.Isotypic.Change.moveCorner
#check @PhaseTwo.Isotypic.Change.moveCorner_smul
#print axioms PhaseTwo.Isotypic.Change.moveCorner_smul
#check @PhaseTwo.Isotypic.Change.corner_finrank
#print axioms PhaseTwo.Isotypic.Change.corner_finrank
#check @PhaseTwo.Isotypic.move_multiplicity
#print axioms PhaseTwo.Isotypic.move_multiplicity
#check @PhaseTwo.Isotypic.orbit_multiplicity
#print axioms PhaseTwo.Isotypic.orbit_multiplicity
#check @PhaseTwo.Isotypic.grouped_with_change
#print axioms PhaseTwo.Isotypic.grouped_with_change
#check @PhaseTwo.Isotypic.Layer
#print axioms PhaseTwo.Isotypic.Layer
#check @PhaseTwo.Isotypic.layer
#print axioms PhaseTwo.Isotypic.layer
#check @PhaseTwo.Isotypic.Filtered
#print axioms PhaseTwo.Isotypic.Filtered
#check @PhaseTwo.Isotypic.filtered
#print axioms PhaseTwo.Isotypic.filtered
#check @PhaseTwo.Isotypic.ext_source
#print axioms PhaseTwo.Isotypic.ext_source
#check @PhaseTwo.Isotypic.ext_kernel
#print axioms PhaseTwo.Isotypic.ext_kernel
#check @PhaseTwo.Isotypic.bar_source
#print axioms PhaseTwo.Isotypic.bar_source
#check @PhaseTwo.Isotypic.bar_kernel
#print axioms PhaseTwo.Isotypic.bar_kernel
#check @PhaseTwo.Isotypic.tate_source
#print axioms PhaseTwo.Isotypic.tate_source
#check @PhaseTwo.Isotypic.tate_kernel
#print axioms PhaseTwo.Isotypic.tate_kernel
#check @PhaseTwo.Isotypic.Grouped.Entries
#print axioms PhaseTwo.Isotypic.Grouped.Entries
#check @PhaseTwo.Isotypic.Grouped.cutMap
#print axioms PhaseTwo.Isotypic.Grouped.cutMap
#check @PhaseTwo.Isotypic.Grouped.cut_bijective
#print axioms PhaseTwo.Isotypic.Grouped.cut_bijective
#check @PhaseTwo.Isotypic.Grouped.cutEquiv
#print axioms PhaseTwo.Isotypic.Grouped.cutEquiv
#check @PhaseTwo.Isotypic.Grouped.orbitEquiv
#print axioms PhaseTwo.Isotypic.Grouped.orbitEquiv
#check @PhaseTwo.Isotypic.Grouped.orbitEquiv_apply
#print axioms PhaseTwo.Isotypic.Grouped.orbitEquiv_apply
#check @PhaseTwo.Isotypic.Grouped.extension
#print axioms PhaseTwo.Isotypic.Grouped.extension
#check @PhaseTwo.Isotypic.Grouped.embed
#print axioms PhaseTwo.Isotypic.Grouped.embed
#check @PhaseTwo.Isotypic.Grouped.embed_injective
#print axioms PhaseTwo.Isotypic.Grouped.embed_injective
#check @PhaseTwo.Isotypic.Grouped.mem_embed
#print axioms PhaseTwo.Isotypic.Grouped.mem_embed
#check @PhaseTwo.Isotypic.Grouped.embed_stable
#print axioms PhaseTwo.Isotypic.Grouped.embed_stable
#check @PhaseTwo.Isotypic.Grouped.component
#print axioms PhaseTwo.Isotypic.Grouped.component
#check @PhaseTwo.Isotypic.Grouped.component_apply
#print axioms PhaseTwo.Isotypic.Grouped.component_apply
#check @PhaseTwo.Isotypic.Grouped.rational
#print axioms PhaseTwo.Isotypic.Grouped.rational
#check @PhaseTwo.Isotypic.Grouped.cell
#print axioms PhaseTwo.Isotypic.Grouped.cell
#check @PhaseTwo.Isotypic.Grouped.cellEquiv
#print axioms PhaseTwo.Isotypic.Grouped.cellEquiv
#check @PhaseTwo.Isotypic.Grouped.move_cell
#print axioms PhaseTwo.Isotypic.Grouped.move_cell
#check @PhaseTwo.Isotypic.Grouped.back_cell
#print axioms PhaseTwo.Isotypic.Grouped.back_cell
#check @PhaseTwo.Isotypic.Grouped.moveCell
#print axioms PhaseTwo.Isotypic.Grouped.moveCell
#check @PhaseTwo.Isotypic.Grouped.tensor_smul
#print axioms PhaseTwo.Isotypic.Grouped.tensor_smul
#check @PhaseTwo.Isotypic.Grouped.cell_finrank
#print axioms PhaseTwo.Isotypic.Grouped.cell_finrank
#check @PhaseTwo.Isotypic.Grouped.cell_rank
#print axioms PhaseTwo.Isotypic.Grouped.cell_rank
#check @PhaseTwo.Isotypic.Grouped.orbit_cell_rank
#print axioms PhaseTwo.Isotypic.Grouped.orbit_cell_rank
#check @PhaseTwo.Isotypic.Grouped.induced_rank
#print axioms PhaseTwo.Isotypic.Grouped.induced_rank
#check @PhaseTwo.Isotypic.Grouped.space_rank
#print axioms PhaseTwo.Isotypic.Grouped.space_rank
#check @PhaseTwo.Isotypic.Grouped.space_rank_eq
#print axioms PhaseTwo.Isotypic.Grouped.space_rank_eq
#check @PhaseTwo.Isotypic.LeviFiltrations
#print axioms PhaseTwo.Isotypic.LeviFiltrations
#check @PhaseTwo.Isotypic.levi_filtrations
#print axioms PhaseTwo.Isotypic.levi_filtrations
#check @PhaseTwo.Isotypic.Simultaneous
#print axioms PhaseTwo.Isotypic.Simultaneous
#check @PhaseTwo.Isotypic.simultaneous
#print axioms PhaseTwo.Isotypic.simultaneous
#check @PhaseTwo.Isotypic.levi_galois
#print axioms PhaseTwo.Isotypic.levi_galois
