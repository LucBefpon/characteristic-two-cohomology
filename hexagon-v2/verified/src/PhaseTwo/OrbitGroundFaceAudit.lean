import PhaseTwo.OrbitGroundFaceGeometric
import PhaseTwo.OrbitGroundFaceLift
import PhaseTwo.OrbitGroundFaceGeoStrict
import PhaseTwo.OrbitGroundFaceGeoChart
import PhaseTwo.OrbitGroundFaceGeoRead
import PhaseTwo.OrbitGroundFaceHeight
import PhaseTwo.OrbitGroundFaceStrict
import PhaseTwo.OrbitGroundFaceRows
import PhaseTwo.OrbitGroundFaceSplitSupport
import PhaseTwo.OrbitGroundFaceSplit
import PhaseTwo.OrbitGroundFaceBase
import PhaseTwo.OrbitGroundFaceCut
import PhaseTwo.OrbitGroundFaceSelect
import PhaseTwo.OrbitGroundFaceProduct
import PhaseTwo.OrbitGroundFaceSection
import PhaseTwo.OrbitGroundFaceRational
import PhaseTwo.OrbitGroundFaceSupport
import PhaseTwo.OrbitGroundFaceTransport
import PhaseTwo.OrbitGroundFaceTower
import PhaseTwo.OrbitGroundFaceRetraction
import PhaseTwo.OrbitGroundFaceBar
import PhaseTwo.OrbitGroundFaceCanonical
import PhaseTwo.OrbitGroundFaceOrbit
import PhaseTwo.OrbitGroundFaceDirect
import PhaseTwo.OrbitGroundFaceCorners
import PhaseTwo.OrbitGroundFaceMinimal
import PhaseTwo.OrbitGroundFaceParts
import PhaseTwo.OrbitGroundFaceIntrinsic
import PhaseTwo.OrbitGroundFaceAction
import PhaseTwo.OrbitGroundFaceLabels
import PhaseTwo.OrbitGroundFaceEntries
import PhaseTwo.OrbitGroundFaceFields
import PhaseTwo.OrbitGroundFaceDescription
import PhaseTwo.OrbitGroundFaceDescribe
import PhaseTwo.OrbitGroundFaceOrdinary
import PhaseTwo.OrbitGroundFaceOnFace
import PhaseTwo.OrbitGroundFaceScalar
import PhaseTwo.OrbitGroundFaceBaseLift
import PhaseTwo.OrbitGroundFaceAlgebra
import PhaseTwo.OrbitGroundFaceLine
import PhaseTwo.OrbitGroundFacePresentation
import PhaseTwo.OrbitGroundFaceSplitChart
import PhaseTwo.OrbitGroundFaceRationalChart
import PhaseTwo.OrbitGroundFaceAlign
import PhaseTwo.OrbitGroundFaceStar
import PhaseTwo.OrbitGroundFaceStarIndex
import PhaseTwo.OrbitGroundFaceSquare
import PhaseTwo.OrbitGroundFaceTransfer
import PhaseTwo.OrbitGroundFaceThrough
import PhaseTwo.OrbitGroundFaceDerived
import PhaseTwo.OrbitGroundFaceGroup
import PhaseTwo.OrbitGroundFaceTate
import PhaseTwo.OrbitGroundFaceAll
import PhaseTwo.OrbitGroundFaceChartTransfer
import PhaseTwo.OrbitGroundFaceBoth
import PhaseTwo.OrbitGroundFaceBaseAll

open PhaseTwo.OrbitGroundFace

#check @PhaseTwo.OrbitGroundFace.geoFil
#print axioms PhaseTwo.OrbitGroundFace.geoFil
#check @PhaseTwo.OrbitGroundFace.cup_preserves
#print axioms PhaseTwo.OrbitGroundFace.cup_preserves
#check @PhaseTwo.OrbitGroundFace.cupMap
#print axioms PhaseTwo.OrbitGroundFace.cupMap
#check @PhaseTwo.OrbitGroundFace.ambient
#print axioms PhaseTwo.OrbitGroundFace.ambient
#check @PhaseTwo.OrbitGroundFace.localRing
#print axioms PhaseTwo.OrbitGroundFace.localRing
#check @PhaseTwo.OrbitGroundFace.compare_graded
#print axioms PhaseTwo.OrbitGroundFace.compare_graded
#check @PhaseTwo.OrbitGroundFace.geo_square
#print axioms PhaseTwo.OrbitGroundFace.geo_square
#check @PhaseTwo.OrbitGroundFace.liftHeight
#print axioms PhaseTwo.OrbitGroundFace.liftHeight
#check @PhaseTwo.OrbitGroundFace.geo_strict
#print axioms PhaseTwo.OrbitGroundFace.geo_strict
#check @PhaseTwo.OrbitGroundFace.graded_surj
#print axioms PhaseTwo.OrbitGroundFace.graded_surj
#check @PhaseTwo.OrbitGroundFace.chart
#print axioms PhaseTwo.OrbitGroundFace.chart
#check @PhaseTwo.OrbitGroundFace.chart_value
#print axioms PhaseTwo.OrbitGroundFace.chart_value
#check @PhaseTwo.OrbitGroundFace.chart_degree
#print axioms PhaseTwo.OrbitGroundFace.chart_degree
#check @PhaseTwo.OrbitGroundFace.chart_square
#print axioms PhaseTwo.OrbitGroundFace.chart_square
#check @PhaseTwo.OrbitGroundFace.chart_kernel
#print axioms PhaseTwo.OrbitGroundFace.chart_kernel
#check @PhaseTwo.OrbitGroundFace.geoDegree
#print axioms PhaseTwo.OrbitGroundFace.geoDegree
#check @PhaseTwo.OrbitGroundFace.chart_surviving
#print axioms PhaseTwo.OrbitGroundFace.chart_surviving
#check @PhaseTwo.OrbitGroundFace.geo_read
#print axioms PhaseTwo.OrbitGroundFace.geo_read
#check @PhaseTwo.OrbitGroundFace.coneHeight
#print axioms PhaseTwo.OrbitGroundFace.coneHeight
#check @PhaseTwo.OrbitGroundFace.coneHeight_eq
#print axioms PhaseTwo.OrbitGroundFace.coneHeight_eq
#check @PhaseTwo.OrbitGroundFace.coneDegree
#print axioms PhaseTwo.OrbitGroundFace.coneDegree
#check @PhaseTwo.OrbitGroundFace.coneActions
#print axioms PhaseTwo.OrbitGroundFace.coneActions
#check @PhaseTwo.OrbitGroundFace.restrictBar
#print axioms PhaseTwo.OrbitGroundFace.restrictBar
#check @PhaseTwo.OrbitGroundFace.restrictBar_equiv
#print axioms PhaseTwo.OrbitGroundFace.restrictBar_equiv
#check @PhaseTwo.OrbitGroundFace.restrictBar_preserves
#print axioms PhaseTwo.OrbitGroundFace.restrictBar_preserves
#check @PhaseTwo.OrbitGroundFace.barArrow
#print axioms PhaseTwo.OrbitGroundFace.barArrow
#check @PhaseTwo.OrbitGroundFace.barArrow_equivariant
#print axioms PhaseTwo.OrbitGroundFace.barArrow_equivariant
#check @PhaseTwo.OrbitGroundFace.barArrow_twist
#print axioms PhaseTwo.OrbitGroundFace.barArrow_twist
#check @PhaseTwo.OrbitGroundFace.cone_geom
#print axioms PhaseTwo.OrbitGroundFace.cone_geom
#check @PhaseTwo.OrbitGroundFace.restrictBar_scalar
#print axioms PhaseTwo.OrbitGroundFace.restrictBar_scalar
#check @PhaseTwo.OrbitGroundFace.barArrow_scalar
#print axioms PhaseTwo.OrbitGroundFace.barArrow_scalar
#check @PhaseTwo.OrbitGroundFace.restrictBar_strict
#print axioms PhaseTwo.OrbitGroundFace.restrictBar_strict
#check @PhaseTwo.OrbitGroundFace.barArrow_onto
#print axioms PhaseTwo.OrbitGroundFace.barArrow_onto
#check @PhaseTwo.OrbitGroundFace.barArrow_grade
#print axioms PhaseTwo.OrbitGroundFace.barArrow_grade
#check @PhaseTwo.OrbitGroundFace.project_zero
#print axioms PhaseTwo.OrbitGroundFace.project_zero
#check @PhaseTwo.OrbitGroundFace.support_le
#print axioms PhaseTwo.OrbitGroundFace.support_le
#check @PhaseTwo.OrbitGroundFace.same_support
#print axioms PhaseTwo.OrbitGroundFace.same_support
#check @PhaseTwo.OrbitGroundFace.barGeometric
#print axioms PhaseTwo.OrbitGroundFace.barGeometric
#check @PhaseTwo.OrbitGroundFace.normalized_support
#print axioms PhaseTwo.OrbitGroundFace.normalized_support
#check @PhaseTwo.OrbitGroundFace.layer_support
#print axioms PhaseTwo.OrbitGroundFace.layer_support
#check @PhaseTwo.OrbitGroundFace.geometric_support
#print axioms PhaseTwo.OrbitGroundFace.geometric_support
#check @PhaseTwo.OrbitGroundFace.coneDegree_geom
#print axioms PhaseTwo.OrbitGroundFace.coneDegree_geom
#check @PhaseTwo.OrbitGroundFace.recover_rows
#print axioms PhaseTwo.OrbitGroundFace.recover_rows
#check @PhaseTwo.OrbitGroundFace.split_read
#print axioms PhaseTwo.OrbitGroundFace.split_read
#check @PhaseTwo.OrbitGroundFace.cone_base
#print axioms PhaseTwo.OrbitGroundFace.cone_base
#check @PhaseTwo.OrbitGroundFace.coneDegree_base
#print axioms PhaseTwo.OrbitGroundFace.coneDegree_base
#check @PhaseTwo.OrbitGroundFace.restrictBar_base
#print axioms PhaseTwo.OrbitGroundFace.restrictBar_base
#check @PhaseTwo.OrbitGroundFace.barArrow_base
#print axioms PhaseTwo.OrbitGroundFace.barArrow_base
#check @PhaseTwo.OrbitGroundFace.tensor_natural
#print axioms PhaseTwo.OrbitGroundFace.tensor_natural
#check @PhaseTwo.OrbitGroundFace.barArrow_tensor
#print axioms PhaseTwo.OrbitGroundFace.barArrow_tensor
#check @PhaseTwo.OrbitGroundFace.extendMap
#print axioms PhaseTwo.OrbitGroundFace.extendMap
#check @PhaseTwo.OrbitGroundFace.extendMap_tmul
#print axioms PhaseTwo.OrbitGroundFace.extendMap_tmul
#check @PhaseTwo.OrbitGroundFace.extendMap_permute
#print axioms PhaseTwo.OrbitGroundFace.extendMap_permute
#check @PhaseTwo.OrbitGroundFace.Cut
#print axioms PhaseTwo.OrbitGroundFace.Cut
#check @PhaseTwo.OrbitGroundFace.Cut.visible
#print axioms PhaseTwo.OrbitGroundFace.Cut.visible
#check @PhaseTwo.OrbitGroundFace.Cut.move
#print axioms PhaseTwo.OrbitGroundFace.Cut.move
#check @PhaseTwo.OrbitGroundFace.Cut.move_iff
#print axioms PhaseTwo.OrbitGroundFace.Cut.move_iff
#check @PhaseTwo.OrbitGroundFace.Cut.orbit_iff
#print axioms PhaseTwo.OrbitGroundFace.Cut.orbit_iff
#check @PhaseTwo.OrbitGroundFace.active
#print axioms PhaseTwo.OrbitGroundFace.active
#check @PhaseTwo.OrbitGroundFace.Cut.active_index
#print axioms PhaseTwo.OrbitGroundFace.Cut.active_index
#check @PhaseTwo.OrbitGroundFace.Cut.active_iff
#print axioms PhaseTwo.OrbitGroundFace.Cut.active_iff
#check @PhaseTwo.OrbitGroundFace.Cut.read_select
#print axioms PhaseTwo.OrbitGroundFace.Cut.read_select
#check @PhaseTwo.OrbitGroundFace.Cut.zero_iff
#print axioms PhaseTwo.OrbitGroundFace.Cut.zero_iff
#check @PhaseTwo.OrbitGroundFace.Cut.equal
#print axioms PhaseTwo.OrbitGroundFace.Cut.equal
#check @PhaseTwo.OrbitGroundFace.Cut.fix
#print axioms PhaseTwo.OrbitGroundFace.Cut.fix
#check @PhaseTwo.OrbitGroundFace.Cut.inactive
#print axioms PhaseTwo.OrbitGroundFace.Cut.inactive
#check @PhaseTwo.OrbitGroundFace.Cut.select_fixed
#print axioms PhaseTwo.OrbitGroundFace.Cut.select_fixed
#check @PhaseTwo.OrbitGroundFace.Cut.select_one
#print axioms PhaseTwo.OrbitGroundFace.Cut.select_one
#check @PhaseTwo.OrbitGroundFace.Cut.select_product
#print axioms PhaseTwo.OrbitGroundFace.Cut.select_product
#check @PhaseTwo.OrbitGroundFace.Cut.select_pair
#print axioms PhaseTwo.OrbitGroundFace.Cut.select_pair
#check @PhaseTwo.OrbitGroundFace.Cut.select_mul
#print axioms PhaseTwo.OrbitGroundFace.Cut.select_mul
#check @PhaseTwo.OrbitGroundFace.Cut.projectAlg
#print axioms PhaseTwo.OrbitGroundFace.Cut.projectAlg
#check @PhaseTwo.OrbitGroundFace.Cut.section_exists
#print axioms PhaseTwo.OrbitGroundFace.Cut.section_exists
#check @PhaseTwo.OrbitGroundFace.section_unique
#print axioms PhaseTwo.OrbitGroundFace.section_unique
#check @PhaseTwo.OrbitGroundFace.RationalSection
#print axioms PhaseTwo.OrbitGroundFace.RationalSection
#check @PhaseTwo.OrbitGroundFace.Strict
#print axioms PhaseTwo.OrbitGroundFace.Strict
#check @PhaseTwo.OrbitGroundFace.Strict.commutant
#print axioms PhaseTwo.OrbitGroundFace.Strict.commutant
#check @PhaseTwo.OrbitGroundFace.Strict.of_commutant
#print axioms PhaseTwo.OrbitGroundFace.Strict.of_commutant
#check @PhaseTwo.OrbitGroundFace.Strict.unique
#print axioms PhaseTwo.OrbitGroundFace.Strict.unique
#check @PhaseTwo.OrbitGroundFace.Strict.section_exists
#print axioms PhaseTwo.OrbitGroundFace.Strict.section_exists
#check @PhaseTwo.OrbitGroundFace.Strict.selected
#print axioms PhaseTwo.OrbitGroundFace.Strict.selected
#check @PhaseTwo.OrbitGroundFace.degree_over
#print axioms PhaseTwo.OrbitGroundFace.degree_over
#check @PhaseTwo.OrbitGroundFace.Supports
#print axioms PhaseTwo.OrbitGroundFace.Supports
#check @PhaseTwo.OrbitGroundFace.Supports.degree_select
#print axioms PhaseTwo.OrbitGroundFace.Supports.degree_select
#check @PhaseTwo.OrbitGroundFace.Supports.degrees
#print axioms PhaseTwo.OrbitGroundFace.Supports.degrees
#check @PhaseTwo.OrbitGroundFace.supports_of_tensor
#print axioms PhaseTwo.OrbitGroundFace.supports_of_tensor
#check @PhaseTwo.OrbitGroundFace.project_unit
#print axioms PhaseTwo.OrbitGroundFace.project_unit
#check @PhaseTwo.OrbitGroundFace.kept
#print axioms PhaseTwo.OrbitGroundFace.kept
#check @PhaseTwo.OrbitGroundFace.in_chart
#print axioms PhaseTwo.OrbitGroundFace.in_chart
#check @PhaseTwo.OrbitGroundFace.unit_chart
#print axioms PhaseTwo.OrbitGroundFace.unit_chart
#check @PhaseTwo.OrbitGroundFace.support
#print axioms PhaseTwo.OrbitGroundFace.support
#check @PhaseTwo.OrbitGroundFace.Retraction
#print axioms PhaseTwo.OrbitGroundFace.Retraction
#check @PhaseTwo.OrbitGroundFace.Retraction.right
#print axioms PhaseTwo.OrbitGroundFace.Retraction.right
#check @PhaseTwo.OrbitGroundFace.Retraction.equivariant
#print axioms PhaseTwo.OrbitGroundFace.Retraction.equivariant
#check @PhaseTwo.OrbitGroundFace.Retraction.grade
#print axioms PhaseTwo.OrbitGroundFace.Retraction.grade
#check @PhaseTwo.OrbitGroundFace.Retraction.joint
#print axioms PhaseTwo.OrbitGroundFace.Retraction.joint
#check @PhaseTwo.OrbitGroundFace.retraction_unique
#print axioms PhaseTwo.OrbitGroundFace.retraction_unique
#check @PhaseTwo.OrbitGroundFace.Supports.retract
#print axioms PhaseTwo.OrbitGroundFace.Supports.retract
#check @PhaseTwo.OrbitGroundFace.Retraction.select
#print axioms PhaseTwo.OrbitGroundFace.Retraction.select
#check @PhaseTwo.OrbitGroundFace.BarRetraction
#print axioms PhaseTwo.OrbitGroundFace.BarRetraction
#check @PhaseTwo.OrbitGroundFace.strict_bar
#print axioms PhaseTwo.OrbitGroundFace.strict_bar
#check @PhaseTwo.OrbitGroundFace.retract_at
#print axioms PhaseTwo.OrbitGroundFace.retract_at
#check @PhaseTwo.OrbitGroundFace.bar_select
#print axioms PhaseTwo.OrbitGroundFace.bar_select
#check @PhaseTwo.OrbitGroundFace.bar_exists
#print axioms PhaseTwo.OrbitGroundFace.bar_exists
#check @PhaseTwo.OrbitGroundFace.barRetraction
#print axioms PhaseTwo.OrbitGroundFace.barRetraction
#check @PhaseTwo.OrbitGroundFace.imageRow
#print axioms PhaseTwo.OrbitGroundFace.imageRow
#check @PhaseTwo.OrbitGroundFace.Cut.selected
#print axioms PhaseTwo.OrbitGroundFace.Cut.selected
#check @PhaseTwo.OrbitGroundFace.Cut.projection_eq
#print axioms PhaseTwo.OrbitGroundFace.Cut.projection_eq
#check @PhaseTwo.OrbitGroundFace.Cut.killed
#print axioms PhaseTwo.OrbitGroundFace.Cut.killed
#check @PhaseTwo.OrbitGroundFace.Cut.rowEquiv
#print axioms PhaseTwo.OrbitGroundFace.Cut.rowEquiv
#check @PhaseTwo.OrbitGroundFace.Cut.alive
#print axioms PhaseTwo.OrbitGroundFace.Cut.alive
#check @PhaseTwo.OrbitGroundFace.Cut.alive_iff
#print axioms PhaseTwo.OrbitGroundFace.Cut.alive_iff
#check @PhaseTwo.OrbitGroundFace.Cut.image_indep
#print axioms PhaseTwo.OrbitGroundFace.Cut.image_indep
#check @PhaseTwo.OrbitGroundFace.Cut.image_total
#print axioms PhaseTwo.OrbitGroundFace.Cut.image_total
#check @PhaseTwo.OrbitGroundFace.Cut.image_direct
#print axioms PhaseTwo.OrbitGroundFace.Cut.image_direct
#check @PhaseTwo.OrbitGroundFace.Cut.image_layer
#print axioms PhaseTwo.OrbitGroundFace.Cut.image_layer
#check @PhaseTwo.OrbitGroundFace.Retraction.upEnd
#print axioms PhaseTwo.OrbitGroundFace.Retraction.upEnd
#check @PhaseTwo.OrbitGroundFace.Retraction.downEnd
#print axioms PhaseTwo.OrbitGroundFace.Retraction.downEnd
#check @PhaseTwo.OrbitGroundFace.Retraction.up_apply
#print axioms PhaseTwo.OrbitGroundFace.Retraction.up_apply
#check @PhaseTwo.OrbitGroundFace.Retraction.down_apply
#print axioms PhaseTwo.OrbitGroundFace.Retraction.down_apply
#check @PhaseTwo.OrbitGroundFace.Retraction.up_zero
#print axioms PhaseTwo.OrbitGroundFace.Retraction.up_zero
#check @PhaseTwo.OrbitGroundFace.Retraction.down_zero
#print axioms PhaseTwo.OrbitGroundFace.Retraction.down_zero
#check @PhaseTwo.OrbitGroundFace.Retraction.up_comp
#print axioms PhaseTwo.OrbitGroundFace.Retraction.up_comp
#check @PhaseTwo.OrbitGroundFace.Retraction.down_up
#print axioms PhaseTwo.OrbitGroundFace.Retraction.down_up
#check @PhaseTwo.OrbitGroundFace.Retraction.up_inj
#print axioms PhaseTwo.OrbitGroundFace.Retraction.up_inj
#check @PhaseTwo.OrbitGroundFace.Retraction.up_mem
#print axioms PhaseTwo.OrbitGroundFace.Retraction.up_mem
#check @PhaseTwo.OrbitGroundFace.Retraction.down_mem
#print axioms PhaseTwo.OrbitGroundFace.Retraction.down_mem
#check @PhaseTwo.OrbitGroundFace.Retraction.lift_commute
#print axioms PhaseTwo.OrbitGroundFace.Retraction.lift_commute
#check @PhaseTwo.OrbitGroundFace.Retraction.down_map
#print axioms PhaseTwo.OrbitGroundFace.Retraction.down_map
#check @PhaseTwo.OrbitGroundFace.Retraction.down_comp
#print axioms PhaseTwo.OrbitGroundFace.Retraction.down_comp
#check @PhaseTwo.OrbitGroundFace.Retraction.up_down
#print axioms PhaseTwo.OrbitGroundFace.Retraction.up_down
#check @PhaseTwo.OrbitGroundFace.Retraction.up_below
#print axioms PhaseTwo.OrbitGroundFace.Retraction.up_below
#check @PhaseTwo.OrbitGroundFace.Retraction.up_minimal_iff
#print axioms PhaseTwo.OrbitGroundFace.Retraction.up_minimal_iff
#check @PhaseTwo.OrbitGroundFace.Retraction.ambient
#print axioms PhaseTwo.OrbitGroundFace.Retraction.ambient
#check @PhaseTwo.OrbitGroundFace.Retraction.ambient_val
#print axioms PhaseTwo.OrbitGroundFace.Retraction.ambient_val
#check @PhaseTwo.OrbitGroundFace.Retraction.up_down_label
#print axioms PhaseTwo.OrbitGroundFace.Retraction.up_down_label
#check @PhaseTwo.OrbitGroundFace.Retraction.ambient_range
#print axioms PhaseTwo.OrbitGroundFace.Retraction.ambient_range
#check @PhaseTwo.OrbitGroundFace.Retraction.lift_injective
#print axioms PhaseTwo.OrbitGroundFace.Retraction.lift_injective
#check @PhaseTwo.OrbitGroundFace.Retraction.ambient_apply
#print axioms PhaseTwo.OrbitGroundFace.Retraction.ambient_apply
#check @PhaseTwo.OrbitGroundFace.Retraction.ambient_lift
#print axioms PhaseTwo.OrbitGroundFace.Retraction.ambient_lift
#check @PhaseTwo.OrbitGroundFace.Retraction.ambient_part
#print axioms PhaseTwo.OrbitGroundFace.Retraction.ambient_part
#check @PhaseTwo.OrbitGroundFace.Retraction.map_part
#print axioms PhaseTwo.OrbitGroundFace.Retraction.map_part
#check @PhaseTwo.OrbitGroundFace.Retraction.partEquiv
#print axioms PhaseTwo.OrbitGroundFace.Retraction.partEquiv
#check @PhaseTwo.OrbitGroundFace.Retraction.partEquiv_apply
#print axioms PhaseTwo.OrbitGroundFace.Retraction.partEquiv_apply
#check @PhaseTwo.OrbitGroundFace.Retraction.part_grade
#print axioms PhaseTwo.OrbitGroundFace.Retraction.part_grade
#check @PhaseTwo.OrbitGroundFace.Retraction.part_occurs
#print axioms PhaseTwo.OrbitGroundFace.Retraction.part_occurs
#check @PhaseTwo.OrbitGroundFace.Retraction.down_lift
#print axioms PhaseTwo.OrbitGroundFace.Retraction.down_lift
#check @PhaseTwo.OrbitGroundFace.Retraction.canonical
#print axioms PhaseTwo.OrbitGroundFace.Retraction.canonical
#check @PhaseTwo.OrbitGroundFace.Retraction.bidegree
#print axioms PhaseTwo.OrbitGroundFace.Retraction.bidegree
#check @PhaseTwo.OrbitGroundFace.Retraction.adjust
#print axioms PhaseTwo.OrbitGroundFace.Retraction.adjust
#check @PhaseTwo.OrbitGroundFace.Retraction.down_range
#print axioms PhaseTwo.OrbitGroundFace.Retraction.down_range
#check @PhaseTwo.OrbitGroundFace.Retraction.ambient_image
#print axioms PhaseTwo.OrbitGroundFace.Retraction.ambient_image
#check @PhaseTwo.OrbitGroundFace.Retraction.ambient_active
#print axioms PhaseTwo.OrbitGroundFace.Retraction.ambient_active
#check @PhaseTwo.OrbitGroundFace.Retraction.labels
#print axioms PhaseTwo.OrbitGroundFace.Retraction.labels
#check @PhaseTwo.OrbitGroundFace.Retraction.labels_ambient
#print axioms PhaseTwo.OrbitGroundFace.Retraction.labels_ambient
#check @PhaseTwo.OrbitGroundFace.Retraction.labels_val
#print axioms PhaseTwo.OrbitGroundFace.Retraction.labels_val
#check @PhaseTwo.OrbitGroundFace.Retraction.labels_part
#print axioms PhaseTwo.OrbitGroundFace.Retraction.labels_part
#check @PhaseTwo.OrbitGroundFace.Retraction.labels_map
#print axioms PhaseTwo.OrbitGroundFace.Retraction.labels_map
#check @PhaseTwo.OrbitGroundFace.Retraction.upMember
#print axioms PhaseTwo.OrbitGroundFace.Retraction.upMember
#check @PhaseTwo.OrbitGroundFace.Retraction.downMember
#print axioms PhaseTwo.OrbitGroundFace.Retraction.downMember
#check @PhaseTwo.OrbitGroundFace.Retraction.upMember_add
#print axioms PhaseTwo.OrbitGroundFace.Retraction.upMember_add
#check @PhaseTwo.OrbitGroundFace.Retraction.upMember_mul
#print axioms PhaseTwo.OrbitGroundFace.Retraction.upMember_mul
#check @PhaseTwo.OrbitGroundFace.Retraction.lift_selected
#print axioms PhaseTwo.OrbitGroundFace.Retraction.lift_selected
#check @PhaseTwo.OrbitGroundFace.Retraction.upMember_scalar
#print axioms PhaseTwo.OrbitGroundFace.Retraction.upMember_scalar
#check @PhaseTwo.OrbitGroundFace.Retraction.entries
#print axioms PhaseTwo.OrbitGroundFace.Retraction.entries
#check @PhaseTwo.OrbitGroundFace.Retraction.entries_apply
#print axioms PhaseTwo.OrbitGroundFace.Retraction.entries_apply
#check @PhaseTwo.OrbitGroundFace.Retraction.entries_inj
#print axioms PhaseTwo.OrbitGroundFace.Retraction.entries_inj
#check @PhaseTwo.OrbitGroundFace.Retraction.entries_down
#print axioms PhaseTwo.OrbitGroundFace.Retraction.entries_down
#check @PhaseTwo.OrbitGroundFace.Retraction.fieldEquiv
#print axioms PhaseTwo.OrbitGroundFace.Retraction.fieldEquiv
#check @PhaseTwo.OrbitGroundFace.Retraction.fieldEquiv_down
#print axioms PhaseTwo.OrbitGroundFace.Retraction.fieldEquiv_down
#check @PhaseTwo.OrbitGroundFace.faceLabels
#print axioms PhaseTwo.OrbitGroundFace.faceLabels
#check @PhaseTwo.OrbitGroundFace.faceLabels_ambient
#print axioms PhaseTwo.OrbitGroundFace.faceLabels_ambient
#check @PhaseTwo.OrbitGroundFace.Description
#print axioms PhaseTwo.OrbitGroundFace.Description
#check @PhaseTwo.OrbitGroundFace.faceSections
#print axioms PhaseTwo.OrbitGroundFace.faceSections
#check @PhaseTwo.OrbitGroundFace.describe
#print axioms PhaseTwo.OrbitGroundFace.describe
#check @PhaseTwo.OrbitGroundFace.barOrdinary
#print axioms PhaseTwo.OrbitGroundFace.barOrdinary
#check @PhaseTwo.OrbitGroundFace.barOrdinary_lift
#print axioms PhaseTwo.OrbitGroundFace.barOrdinary_lift
#check @PhaseTwo.OrbitGroundFace.coneCanonical
#print axioms PhaseTwo.OrbitGroundFace.coneCanonical
#check @PhaseTwo.OrbitGroundFace.coneRelative
#print axioms PhaseTwo.OrbitGroundFace.coneRelative
#check @PhaseTwo.OrbitGroundFace.coneLabels
#print axioms PhaseTwo.OrbitGroundFace.coneLabels
#check @PhaseTwo.OrbitGroundFace.coneLabels_iff
#print axioms PhaseTwo.OrbitGroundFace.coneLabels_iff
#check @PhaseTwo.OrbitGroundFace.coneLabels_occurs
#print axioms PhaseTwo.OrbitGroundFace.coneLabels_occurs
#check @PhaseTwo.OrbitGroundFace.barDescription
#print axioms PhaseTwo.OrbitGroundFace.barDescription
#check @PhaseTwo.OrbitGroundFace.coneLabels_test
#print axioms PhaseTwo.OrbitGroundFace.coneLabels_test
#check @PhaseTwo.OrbitGroundFace.coneLabels_move
#print axioms PhaseTwo.OrbitGroundFace.coneLabels_move
#check @PhaseTwo.OrbitGroundFace.map_equivariant
#print axioms PhaseTwo.OrbitGroundFace.map_equivariant
#check @PhaseTwo.OrbitGroundFace.Retraction.lift_map
#print axioms PhaseTwo.OrbitGroundFace.Retraction.lift_map
#check @PhaseTwo.OrbitGroundFace.Retraction.lift_base
#print axioms PhaseTwo.OrbitGroundFace.Retraction.lift_base
#check @PhaseTwo.OrbitGroundFace.bar_lift
#print axioms PhaseTwo.OrbitGroundFace.bar_lift
#check @PhaseTwo.OrbitGroundFace.bar_lift_tensor
#print axioms PhaseTwo.OrbitGroundFace.bar_lift_tensor
#check @PhaseTwo.OrbitGroundFace.section_one
#print axioms PhaseTwo.OrbitGroundFace.section_one
#check @PhaseTwo.OrbitGroundFace.sectionAlgebra
#print axioms PhaseTwo.OrbitGroundFace.sectionAlgebra
#check @PhaseTwo.OrbitGroundFace.section_iff
#print axioms PhaseTwo.OrbitGroundFace.section_iff
#check @PhaseTwo.OrbitGroundFace.Retraction.read_preserved
#print axioms PhaseTwo.OrbitGroundFace.Retraction.read_preserved
#check @PhaseTwo.OrbitGroundFace.Retraction.read_missing
#print axioms PhaseTwo.OrbitGroundFace.Retraction.read_missing
#check @PhaseTwo.OrbitGroundFace.Retraction.in_section
#print axioms PhaseTwo.OrbitGroundFace.Retraction.in_section
#check @PhaseTwo.OrbitGroundFace.Retraction.lift_fixed
#print axioms PhaseTwo.OrbitGroundFace.Retraction.lift_fixed
#check @PhaseTwo.OrbitGroundFace.coefficient
#print axioms PhaseTwo.OrbitGroundFace.coefficient
#check @PhaseTwo.OrbitGroundFace.SectionChart
#print axioms PhaseTwo.OrbitGroundFace.SectionChart
#check @PhaseTwo.OrbitGroundFace.along_rational
#print axioms PhaseTwo.OrbitGroundFace.along_rational
#check @PhaseTwo.OrbitGroundFace.Retraction.sectionEquiv
#print axioms PhaseTwo.OrbitGroundFace.Retraction.sectionEquiv
#check @PhaseTwo.OrbitGroundFace.Retraction.sectionEquiv_apply
#print axioms PhaseTwo.OrbitGroundFace.Retraction.sectionEquiv_apply
#check @PhaseTwo.OrbitGroundFace.Retraction.chart
#print axioms PhaseTwo.OrbitGroundFace.Retraction.chart
#check @PhaseTwo.OrbitGroundFace.Retraction.chart_apply
#print axioms PhaseTwo.OrbitGroundFace.Retraction.chart_apply
#check @PhaseTwo.OrbitGroundFace.Retraction.chart_preserved
#print axioms PhaseTwo.OrbitGroundFace.Retraction.chart_preserved
#check @PhaseTwo.OrbitGroundFace.coneChart
#print axioms PhaseTwo.OrbitGroundFace.coneChart
#check @PhaseTwo.OrbitGroundFace.coneChart_lift
#print axioms PhaseTwo.OrbitGroundFace.coneChart_lift
#check @PhaseTwo.OrbitGroundFace.coneChart_restrict
#print axioms PhaseTwo.OrbitGroundFace.coneChart_restrict
#check @PhaseTwo.OrbitGroundFace.Translation
#print axioms PhaseTwo.OrbitGroundFace.Translation
#check @PhaseTwo.OrbitGroundFace.translated
#print axioms PhaseTwo.OrbitGroundFace.translated
#check @PhaseTwo.OrbitGroundFace.SectionChart.coefficient_ext
#print axioms PhaseTwo.OrbitGroundFace.SectionChart.coefficient_ext
#check @PhaseTwo.OrbitGroundFace.SectionChart.scheme
#print axioms PhaseTwo.OrbitGroundFace.SectionChart.scheme
#check @PhaseTwo.OrbitGroundFace.detected
#print axioms PhaseTwo.OrbitGroundFace.detected
#check @PhaseTwo.OrbitGroundFace.congr_face
#print axioms PhaseTwo.OrbitGroundFace.congr_face
#check @PhaseTwo.OrbitGroundFace.align_face
#print axioms PhaseTwo.OrbitGroundFace.align_face
#check @PhaseTwo.OrbitGroundFace.face_based_of_lift
#print axioms PhaseTwo.OrbitGroundFace.face_based_of_lift
#check @PhaseTwo.OrbitGroundFace.face_based
#print axioms PhaseTwo.OrbitGroundFace.face_based
#check @PhaseTwo.OrbitGroundFace.absolute_orbit
#print axioms PhaseTwo.OrbitGroundFace.absolute_orbit
#check @PhaseTwo.OrbitGroundFace.face_index
#print axioms PhaseTwo.OrbitGroundFace.face_index
#check @PhaseTwo.OrbitGroundFace.absolute_field
#print axioms PhaseTwo.OrbitGroundFace.absolute_field
#check @PhaseTwo.OrbitGroundFace.Bigraded
#print axioms PhaseTwo.OrbitGroundFace.Bigraded
#check @PhaseTwo.OrbitGroundFace.Bigraded.refl
#print axioms PhaseTwo.OrbitGroundFace.Bigraded.refl
#check @PhaseTwo.OrbitGroundFace.transfer_map
#print axioms PhaseTwo.OrbitGroundFace.transfer_map
#check @PhaseTwo.OrbitGroundFace.transfer_strict
#print axioms PhaseTwo.OrbitGroundFace.transfer_strict
#check @PhaseTwo.OrbitGroundFace.transfer_inverse
#print axioms PhaseTwo.OrbitGroundFace.transfer_inverse
#check @PhaseTwo.OrbitGroundFace.Bigraded.symm
#print axioms PhaseTwo.OrbitGroundFace.Bigraded.symm
#check @PhaseTwo.OrbitGroundFace.Retraction.transfer_unique
#print axioms PhaseTwo.OrbitGroundFace.Retraction.transfer_unique
#check @PhaseTwo.OrbitGroundFace.Retraction.transfer
#print axioms PhaseTwo.OrbitGroundFace.Retraction.transfer
#check @PhaseTwo.OrbitGroundFace.Retraction.transfer_lift
#print axioms PhaseTwo.OrbitGroundFace.Retraction.transfer_lift
#check @PhaseTwo.OrbitGroundFace.extend_membership
#print axioms PhaseTwo.OrbitGroundFace.extend_membership
#check @PhaseTwo.OrbitGroundFace.extend_square
#print axioms PhaseTwo.OrbitGroundFace.extend_square
#check @PhaseTwo.OrbitGroundFace.Supports.through
#print axioms PhaseTwo.OrbitGroundFace.Supports.through
#check @PhaseTwo.OrbitGroundFace.restrictExt
#print axioms PhaseTwo.OrbitGroundFace.restrictExt
#check @PhaseTwo.OrbitGroundFace.extArrow
#print axioms PhaseTwo.OrbitGroundFace.extArrow
#check @PhaseTwo.OrbitGroundFace.restrictExt_strict
#print axioms PhaseTwo.OrbitGroundFace.restrictExt_strict
#check @PhaseTwo.OrbitGroundFace.homogeneous_ext
#print axioms PhaseTwo.OrbitGroundFace.homogeneous_ext
#check @PhaseTwo.OrbitGroundFace.bar_ext
#print axioms PhaseTwo.OrbitGroundFace.bar_ext
#check @PhaseTwo.OrbitGroundFace.barBigraded
#print axioms PhaseTwo.OrbitGroundFace.barBigraded
#check @PhaseTwo.OrbitGroundFace.extRetraction
#print axioms PhaseTwo.OrbitGroundFace.extRetraction
#check @PhaseTwo.OrbitGroundFace.extArrow_equivariant
#print axioms PhaseTwo.OrbitGroundFace.extArrow_equivariant
#check @PhaseTwo.OrbitGroundFace.extOrdinary
#print axioms PhaseTwo.OrbitGroundFace.extOrdinary
#check @PhaseTwo.OrbitGroundFace.ext_lift
#print axioms PhaseTwo.OrbitGroundFace.ext_lift
#check @PhaseTwo.OrbitGroundFace.groupHeight
#print axioms PhaseTwo.OrbitGroundFace.groupHeight
#check @PhaseTwo.OrbitGroundFace.groupHeight_eq
#print axioms PhaseTwo.OrbitGroundFace.groupHeight_eq
#check @PhaseTwo.OrbitGroundFace.groupActions
#print axioms PhaseTwo.OrbitGroundFace.groupActions
#check @PhaseTwo.OrbitGroundFace.groupPolynomial
#print axioms PhaseTwo.OrbitGroundFace.groupPolynomial
#check @PhaseTwo.OrbitGroundFace.groupDegree
#print axioms PhaseTwo.OrbitGroundFace.groupDegree
#check @PhaseTwo.OrbitGroundFace.groupPolynomial_lift
#print axioms PhaseTwo.OrbitGroundFace.groupPolynomial_lift
#check @PhaseTwo.OrbitGroundFace.equiv_polynomial
#print axioms PhaseTwo.OrbitGroundFace.equiv_polynomial
#check @PhaseTwo.OrbitGroundFace.form_forward
#print axioms PhaseTwo.OrbitGroundFace.form_forward
#check @PhaseTwo.OrbitGroundFace.form_inverse
#print axioms PhaseTwo.OrbitGroundFace.form_inverse
#check @PhaseTwo.OrbitGroundFace.equiv_height
#print axioms PhaseTwo.OrbitGroundFace.equiv_height
#check @PhaseTwo.OrbitGroundFace.formGr
#print axioms PhaseTwo.OrbitGroundFace.formGr
#check @PhaseTwo.OrbitGroundFace.formGr_term
#print axioms PhaseTwo.OrbitGroundFace.formGr_term
#check @PhaseTwo.OrbitGroundFace.formGr_grade
#print axioms PhaseTwo.OrbitGroundFace.formGr_grade
#check @PhaseTwo.OrbitGroundFace.formGr_degree
#print axioms PhaseTwo.OrbitGroundFace.formGr_degree
#check @PhaseTwo.OrbitGroundFace.form_bigraded
#print axioms PhaseTwo.OrbitGroundFace.form_bigraded
#check @PhaseTwo.OrbitGroundFace.form_ordinary
#print axioms PhaseTwo.OrbitGroundFace.form_ordinary
#check @PhaseTwo.OrbitGroundFace.restrictTate
#print axioms PhaseTwo.OrbitGroundFace.restrictTate
#check @PhaseTwo.OrbitGroundFace.tateArrow
#print axioms PhaseTwo.OrbitGroundFace.tateArrow
#check @PhaseTwo.OrbitGroundFace.restrictTate_strict
#print axioms PhaseTwo.OrbitGroundFace.restrictTate_strict
#check @PhaseTwo.OrbitGroundFace.ext_tate
#print axioms PhaseTwo.OrbitGroundFace.ext_tate
#check @PhaseTwo.OrbitGroundFace.splitBigraded
#print axioms PhaseTwo.OrbitGroundFace.splitBigraded
#check @PhaseTwo.OrbitGroundFace.tateRetraction
#print axioms PhaseTwo.OrbitGroundFace.tateRetraction
#check @PhaseTwo.OrbitGroundFace.tate_lift
#print axioms PhaseTwo.OrbitGroundFace.tate_lift
#check @PhaseTwo.OrbitGroundFace.tateArrow_equivariant
#print axioms PhaseTwo.OrbitGroundFace.tateArrow_equivariant
#check @PhaseTwo.OrbitGroundFace.tateOrdinary
#print axioms PhaseTwo.OrbitGroundFace.tateOrdinary
#check @PhaseTwo.OrbitGroundFace.groupCanonical
#print axioms PhaseTwo.OrbitGroundFace.groupCanonical
#check @PhaseTwo.OrbitGroundFace.ext_support
#print axioms PhaseTwo.OrbitGroundFace.ext_support
#check @PhaseTwo.OrbitGroundFace.tate_support
#print axioms PhaseTwo.OrbitGroundFace.tate_support
#check @PhaseTwo.OrbitGroundFace.extDescription
#print axioms PhaseTwo.OrbitGroundFace.extDescription
#check @PhaseTwo.OrbitGroundFace.tateDescription
#print axioms PhaseTwo.OrbitGroundFace.tateDescription
#check @PhaseTwo.OrbitGroundFace.Simultaneous
#print axioms PhaseTwo.OrbitGroundFace.Simultaneous
#check @PhaseTwo.OrbitGroundFace.all
#print axioms PhaseTwo.OrbitGroundFace.all
#check @PhaseTwo.OrbitGroundFace.SectionChart.carry
#print axioms PhaseTwo.OrbitGroundFace.SectionChart.carry
#check @PhaseTwo.OrbitGroundFace.SectionChart.carry_apply
#print axioms PhaseTwo.OrbitGroundFace.SectionChart.carry_apply
#check @PhaseTwo.OrbitGroundFace.groupChart
#print axioms PhaseTwo.OrbitGroundFace.groupChart
#check @PhaseTwo.OrbitGroundFace.cone_group_chart
#print axioms PhaseTwo.OrbitGroundFace.cone_group_chart
#check @PhaseTwo.OrbitGroundFace.charts_action
#print axioms PhaseTwo.OrbitGroundFace.charts_action
#check @PhaseTwo.OrbitGroundFace.ext_chart_lift
#print axioms PhaseTwo.OrbitGroundFace.ext_chart_lift
#check @PhaseTwo.OrbitGroundFace.group_chart_lift
#print axioms PhaseTwo.OrbitGroundFace.group_chart_lift
#check @PhaseTwo.OrbitGroundFace.ext_chart_restrict
#print axioms PhaseTwo.OrbitGroundFace.ext_chart_restrict
#check @PhaseTwo.OrbitGroundFace.group_chart_restrict
#print axioms PhaseTwo.OrbitGroundFace.group_chart_restrict
#check @PhaseTwo.OrbitGroundFace.group_base
#print axioms PhaseTwo.OrbitGroundFace.group_base
#check @PhaseTwo.OrbitGroundFace.groupPolynomial_base
#print axioms PhaseTwo.OrbitGroundFace.groupPolynomial_base
#check @PhaseTwo.OrbitGroundFace.groupDegree_base
#print axioms PhaseTwo.OrbitGroundFace.groupDegree_base
#check @PhaseTwo.OrbitGroundFace.formGr_base
#print axioms PhaseTwo.OrbitGroundFace.formGr_base
#check @PhaseTwo.OrbitGroundFace.extArrow_base
#print axioms PhaseTwo.OrbitGroundFace.extArrow_base
#check @PhaseTwo.OrbitGroundFace.tateArrow_base
#print axioms PhaseTwo.OrbitGroundFace.tateArrow_base
#check @PhaseTwo.OrbitGroundFace.ext_lift_base
#print axioms PhaseTwo.OrbitGroundFace.ext_lift_base
#check @PhaseTwo.OrbitGroundFace.tate_lift_base
#print axioms PhaseTwo.OrbitGroundFace.tate_lift_base
