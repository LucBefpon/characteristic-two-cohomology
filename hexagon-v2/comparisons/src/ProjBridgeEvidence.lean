import ProjBridgeTheorem
import ProjBridgeBase
import ProjBridgeClosed
import ProjBridgeOriginal

/-! Printed statements and axiom dependencies. This inspection file
is downstream of all proof modules. No proof imports this file. -/
set_option autoImplicit false

/- Endpoint signatures, followed by the older anchors. -/
#check @ProjBridge.theorem8_6_closed
#check @ProjBridge.theorem8_6_group_closed
#check @ProjBridge.theorem8_6_projective
#check @ProjBridge.theorem8_6_group_projective
#check @ProjBridge.of_embeddings
#check @ProjBridge.of_local
#check @ProjBridge.closed_loci
#check @ProjBridge.ProjectiveIdeal.apply_model
#check @ProjBridge.Coordinates.conclude
#check @ProjBridge.Coordinates.global
#check @ProjBridge.Coordinates.global_of_stable
#check @ProjBridge.Coordinates.for_sheaf
#check @ProjBridge.Coordinates.twisting_ample
#check @ProjBridge.Coordinates.twisting_invertible
#check @ProjBridge.Coordinates.finite_over_sections
#check @ProjBridge.Coordinates.every_ample
#check @ProjBridge.Coordinates.integral
#check @ProjBridge.Coordinates.unique_center
#check @ProjBridge.Presentation.equivalence
#check @ProjBridge.Presentation.equivalence_coeff
#check @ProjBridge.Presentation.strong
#check @ProjBridge.ModSheaf.power_laws
#check @ProjBridge.ModSheaf.mul_eq
#check @ProjBridge.ModSheaf.iso_sections
#check @ProjBridge.Frames.independent
#check @ProjBridge.Frames.iso
#check @ProjBridge.Power.tensor
#check @ProjBridge.Power.zeroIso
#check @ProjBridge.Power.base_smul
#check @ProjBridge.scalar_product
#check @ProjBridge.baseMap
#check @ProjBridge.base_injective
#check @ProjBridge.base_image
#check @ProjBridge.ModSheaf.firstDegree
#check @ProjBridge.stable_iff
#check @ProjBridge.effective_pair
#check @ProjBridge.retraction_iff
#check @ProjBridge.Coordinates.ample
#check @ProjBridge.Coordinates.coordinate_locus
#check @ProjBridge.Coordinates.diagonal_eq
#check @ProjBridge.Coordinates.preirreducible
#check @ProjBridge.Coordinates.homeomorph
#check @ProjBridge.Coordinates.homeomorph_stalk
#check @ProjBridge.Coordinates.structureEquiv
#check @ProjBridge.Coordinates.structure_natural
#check @ProjBridge.Coordinates.twistEquiv
#check @ProjBridge.Coordinates.twist_multiply
#check @ProjBridge.Coordinates.twist_scalar
#check @ProjBridge.Coordinates.twist_natural
#check @ProjBridge.Coordinates.twist_unit
#check @ProjBridge.Coordinates.chartEquiv
#check @ProjBridge.Coordinates.chart_embedding
#check @ProjBridge.Coordinates.fraction_chart
#check @ProjBridge.Coordinates.homogeneousEquiv
#check @ProjBridge.Coordinates.finite_over_coordinates
#check @ProjBridge.ProjectiveIdeal.recover
#check @ProjBridge.ProjectiveIdeal.fraction
#check @ProjBridge.ProjectiveSpace.reduction
#check @ProjBridge.ProjectiveSpace.fraction_iff
#check @ProjBridge.ProjectiveSpace.germ_iff
#check @ProjBridge.ProjectiveSpace.stalks
#check @ProjBridge.ProjectiveSpace.overlaps
#check @ProjBridge.normal_iff
#check @ProjBridge.Coordinates.twist_algebra
#check @ProjBridge.ProjectiveSpace.reduction_eq
#check @ProjBridge.ProjectiveSpace.twist_sections
#check @ProjBridge.ProjectiveSpace.coordinateMap
#check @ProjBridge.ProjectiveSpace.coordinate_kernel
#check @ProjBridge.ProjectiveSpace.coordinateEquiv
#check @ProjBridge.ProjectiveSpace.coordinate_range
#check @ProjBridge.ProjectiveSpace.coordinate_finite
#check @QuotAtlas.theorem8_6_local
#check @QuotAtlas.theorem8_6_group_local
#check @QuotAtlas.coordinates_of_immersion
#check @Char2Atlas.global_sections
#check @CharTwo.StronglyFRegular.of_affine
#check @CharTwo.Normalization.finiteType
#check @CharTwo.Valuative.integral

/- Expose the principal predicates, including the target inputs. -/
#print ProjBridge.ClosedAtMark
#print ProjBridge.ClosedLoci
#print ProjBridge.AtMark
#print ProjBridge.ProjectiveEmbeddings
#print ProjBridge.ProjectiveConclusion
#print ProjBridge.GloballyFRegular
#print ProjBridge.ModSheaf.Invertible
#print ProjBridge.ModSheaf.Frame
#print ProjBridge.ModSheaf.IsTensor
#print ProjBridge.ModSheaf.AmpleLine
#print ProjBridge.Ample
#print ProjBridge.AffineOpen
#print ProjBridge.nonvanishing
#print ProjBridge.ModSheaf.locus
#print ProjBridge.ModSheaf.sectionAlgebra
#print ProjBridge.SectionAlgebra
#print ProjBridge.Global
#print ProjBridge.Power
#print ProjBridge.ModSheaf.StableAll
#print ProjBridge.ModSheaf.SplitSection
#print ProjBridge.Coordinates
#print ProjBridge.Coordinates.Overlaps
#print ProjBridge.ProjectiveSpace
#print ProjBridge.ProjectiveSpace.locus
#print ProjBridge.ProjectiveSpace.Active
#print ProjBridge.ProjectiveSpace.sheaf
#print ProjBridge.Coordinates.FractionAt
#print ProjBridge.ProjectiveIdeal
#print ProjBridge.ProjectiveIdeal.functionField
#print CharTwo.StronglyFRegular
#print CharTwo.Vertex.FRegular.Strong
#print Char2Atlas.GlobalSections
#print QuotAtlas.OnClosed

/- Older anchors, then explicitly named public roots of the bridge. -/
#print axioms QuotAtlas.theorem8_6_local
#print axioms QuotAtlas.theorem8_6_group_local
#print axioms QuotAtlas.coordinates_of_immersion
#print axioms Char2Atlas.global_sections
#print axioms CharTwo.StronglyFRegular.of_affine
#print axioms CharTwo.Normalization.finiteType
#print axioms CharTwo.Valuative.integral
#print axioms ProjBridge.ModSheaf
#print axioms ProjBridge.ModSheaf.regular
#print axioms ProjBridge.ModSheaf.Frame
#print axioms ProjBridge.ModSheaf.Invertible
#print axioms ProjBridge.ModSheaf.Frame.res
#print axioms ProjBridge.ModSheaf.Frame.trivial
#print axioms ProjBridge.ModSheaf.Frame.trivial_apply
#print axioms ProjBridge.ModSheaf.Frame.natural
#print axioms ProjBridge.ModSheaf.Frame.expansion
#print axioms ProjBridge.ModSheaf.local_ext
#print axioms ProjBridge.ModSheaf.locus
#print axioms ProjBridge.ModSheaf.Hom
#print axioms ProjBridge.ModSheaf.Hom.ext
#print axioms ProjBridge.ModSheaf.Iso
#print axioms ProjBridge.ModSheaf.Iso.symm
#print axioms ProjBridge.ModSheaf.Iso.frame
#print axioms ProjBridge.ModSheaf.Pairing
#print axioms ProjBridge.ModSheaf.IsTensor
#print axioms ProjBridge.coefficients
#print axioms ProjBridge.Power
#print axioms ProjBridge.Power.ext
#print axioms ProjBridge.Power.res
#print axioms ProjBridge.Power.scale
#print axioms ProjBridge.Power.module
#print axioms ProjBridge.Power.scale_val
#print axioms ProjBridge.Power.scale_res
#print axioms ProjBridge.Power.mul
#print axioms ProjBridge.Power.unit
#print axioms ProjBridge.Power.mul_res
#print axioms ProjBridge.Power.glue
#print axioms ProjBridge.powerSheaf
#print axioms ProjBridge.ModSheaf.Pairing.localMap
#print axioms ProjBridge.ModSheaf.Pairing.localMap_res
#print axioms ProjBridge.ModSheaf.Pairing.localMap_pair
#print axioms ProjBridge.ModSheaf.Pairing.pure_local
#print axioms ProjBridge.ModSheaf.Pairing.lift_exists
#print axioms ProjBridge.ModSheaf.Pairing.tensor_of_frames
#print axioms ProjBridge.Power.basis
#print axioms ProjBridge.Power.basis_self
#print axioms ProjBridge.Power.frame
#print axioms ProjBridge.Power.invertible
#print axioms ProjBridge.Power.pairing
#print axioms ProjBridge.Power.mul_basis
#print axioms ProjBridge.Power.tensor
#print axioms ProjBridge.Power.scalars
#print axioms ProjBridge.Power.scalars_val
#print axioms ProjBridge.Power.scalars_bijective
#print axioms ProjBridge.Power.zeroIso
#print axioms ProjBridge.Global
#print axioms ProjBridge.global_ext
#print axioms ProjBridge.globalRing
#print axioms ProjBridge.globalSemiring
#print axioms ProjBridge.globalAlgebra
#print axioms ProjBridge.SectionAlgebra
#print axioms ProjBridge.sectionCommRing
#print axioms ProjBridge.entry
#print axioms ProjBridge.entry_mul
#print axioms ProjBridge.entry_unit
#print axioms ProjBridge.frame_of_multiple
#print axioms ProjBridge.nonvanishing
#print axioms ProjBridge.inverse_at
#print axioms ProjBridge.mem_nonvanishing_iff
#print axioms ProjBridge.AffineOpen
#print axioms ProjBridge.Ample
#print axioms ProjBridge.Coordinates
#print axioms ProjBridge.Coordinates.ratio
#print axioms ProjBridge.Coordinates.finite
#print axioms ProjBridge.Coordinates.compact
#print axioms ProjBridge.Coordinates.regular_at
#print axioms ProjBridge.Coordinates.hyperplane
#print axioms ProjBridge.Coordinates.coordinate
#print axioms ProjBridge.Coordinates.coordinate_basis
#print axioms ProjBridge.Coordinates.covers_coordinate
#print axioms ProjBridge.Coordinates.coordinate_locus
#print axioms ProjBridge.Coordinates.ample
#print axioms ProjBridge.Coordinates.ratioElem
#print axioms ProjBridge.Coordinates.ratio_ne
#print axioms ProjBridge.Coordinates.inverse_ratio
#print axioms ProjBridge.Coordinates.principal
#print axioms ProjBridge.Coordinates.locus_basic
#print axioms ProjBridge.Coordinates.Overlaps
#print axioms ProjBridge.Coordinates.overlaps_of_diagonal
#print axioms ProjBridge.Coordinates.chart_mem
#print axioms ProjBridge.Coordinates.generic_mem
#print axioms ProjBridge.Coordinates.preirreducible
#print axioms ProjBridge.homogenize
#print axioms ProjBridge.eval_scale
#print axioms ProjBridge.Coordinates.equations
#print axioms ProjBridge.Coordinates.chartIdeal
#print axioms ProjBridge.Coordinates.chartMap
#print axioms ProjBridge.Coordinates.chart_val
#print axioms ProjBridge.Coordinates.chart_surj
#print axioms ProjBridge.Coordinates.chart_omitted
#print axioms ProjBridge.Coordinates.chart_homogeneous
#print axioms ProjBridge.Coordinates.chart_vanish
#print axioms ProjBridge.Coordinates.chart_kernel
#print axioms ProjBridge.Coordinates.chartEquiv
#print axioms ProjBridge.Coordinates.chartEquiv_mk
#print axioms ProjBridge.Cone.evaluate
#print axioms ProjBridge.Cone.homogeneous_eval
#print axioms ProjBridge.Cone.coefficient
#print axioms ProjBridge.Cone.vanishes
#print axioms ProjBridge.Cone.homogeneous
#print axioms ProjBridge.Cone.prime
#print axioms ProjBridge.Cone.prime_mem
#print axioms ProjBridge.ProjectiveSpace
#print axioms ProjBridge.homogeneous_le
#print axioms ProjBridge.Coordinates.homogeneousIdeal
#print axioms ProjBridge.Coordinates.homogeneous
#print axioms ProjBridge.Coordinates.prime
#print axioms ProjBridge.Coordinates.equation_iff
#print axioms ProjBridge.Coordinates.closedSet
#print axioms ProjBridge.Coordinates.closed
#print axioms ProjBridge.Coordinates.Model
#print axioms ProjBridge.Coordinates.point_ext
#print axioms ProjBridge.Coordinates.lift_homogeneous
#print axioms ProjBridge.Coordinates.values
#print axioms ProjBridge.Coordinates.values_mem
#print axioms ProjBridge.Coordinates.fromChart
#print axioms ProjBridge.Coordinates.fromChart_mem
#print axioms ProjBridge.Coordinates.fromChart_X
#print axioms ProjBridge.Coordinates.fromChart_injective
#print axioms ProjBridge.ProjectiveIdeal
#print axioms ProjBridge.ProjectiveIdeal.ring
#print axioms ProjBridge.ProjectiveIdeal.coneField
#print axioms ProjBridge.ProjectiveIdeal.quotient
#print axioms ProjBridge.ProjectiveIdeal.quotient_zero
#print axioms ProjBridge.ProjectiveIdeal.v
#print axioms ProjBridge.ProjectiveIdeal.v_ne
#print axioms ProjBridge.ProjectiveIdeal.ratios
#print axioms ProjBridge.ProjectiveIdeal.functionField
#print axioms ProjBridge.ProjectiveIdeal.x
#print axioms ProjBridge.ProjectiveIdeal.x_ne
#print axioms ProjBridge.ProjectiveIdeal.ratio_eq
#print axioms ProjBridge.ProjectiveIdeal.field_le
#print axioms ProjBridge.ProjectiveIdeal.field_eq
#print axioms ProjBridge.ProjectiveIdeal.charts
#print axioms ProjBridge.ProjectiveIdeal.coordinates
#print axioms ProjBridge.ProjectiveIdeal.fraction
#print axioms ProjBridge.ProjectiveIdeal.homogeneous_eval
#print axioms ProjBridge.ProjectiveIdeal.equation
#print axioms ProjBridge.ProjectiveIdeal.recover
#print axioms ProjBridge.homogeneous_comap
#print axioms ProjBridge.ProjectiveSpace.Active
#print axioms ProjBridge.ProjectiveSpace.nonempty
#print axioms ProjBridge.ProjectiveSpace.keep
#print axioms ProjBridge.ProjectiveSpace.projectVar
#print axioms ProjBridge.ProjectiveSpace.project
#print axioms ProjBridge.ProjectiveSpace.keep_X
#print axioms ProjBridge.ProjectiveSpace.project_X
#print axioms ProjBridge.ProjectiveSpace.project_inactive
#print axioms ProjBridge.ProjectiveSpace.keep_homogeneous
#print axioms ProjBridge.ProjectiveSpace.project_homogeneous
#print axioms ProjBridge.ProjectiveSpace.reduced
#print axioms ProjBridge.ProjectiveSpace.project_keep
#print axioms ProjBridge.ProjectiveSpace.keep_project_mod
#print axioms ProjBridge.ProjectiveSpace.project_test
#print axioms ProjBridge.affine_ambient
#print axioms ProjBridge.Frames
#print axioms ProjBridge.Frames.exists_of_invertible
#print axioms ProjBridge.Frames.invertible
#print axioms ProjBridge.Frames.changeOfBasis
#print axioms ProjBridge.Frames.restrict_change
#print axioms ProjBridge.Frames.coordinate_change
#print axioms ProjBridge.Frames.transition
#print axioms ProjBridge.Frames.ofPower
#print axioms ProjBridge.Frames.ofPower_overlap
#print axioms ProjBridge.Frames.ofPower_transition
#print axioms ProjBridge.Frames.transport
#print axioms ProjBridge.Frames.transport_change
#print axioms ProjBridge.Frames.transport_transition
#print axioms ProjBridge.Frames.union
#print axioms ProjBridge.Frames.common
#print axioms ProjBridge.matchingEquiv
#print axioms ProjBridge.matching_mul
#print axioms ProjBridge.Presentation.coeff
#print axioms ProjBridge.Presentation.local_value
#print axioms ProjBridge.Presentation.coeff_mul
#print axioms ProjBridge.Presentation.coeff_unit
#print axioms ProjBridge.Presentation.term
#print axioms ProjBridge.Presentation.term_unit
#print axioms ProjBridge.Presentation.term_mul
#print axioms ProjBridge.Presentation.compare
#print axioms ProjBridge.Presentation.compare_of
#print axioms ProjBridge.Presentation.compare_coeff
#print axioms ProjBridge.Presentation.bijective
#print axioms ProjBridge.Presentation.equivalence
#print axioms ProjBridge.Presentation.equivalence_coeff
#print axioms ProjBridge.Presentation.strong
#print axioms ProjBridge.Presentation.generator_iff
#print axioms ProjBridge.Presentation.changeDegree
#print axioms ProjBridge.Presentation.changeAlgebra
#print axioms ProjBridge.Presentation.change_graded
#print axioms ProjBridge.Presentation.change_locus
#print axioms ProjBridge.Presentation.change_ample
#print axioms ProjBridge.Frames.independent
#print axioms ProjBridge.ModSheaf.Hom.bijective
#print axioms ProjBridge.ModSheaf.Hom.isoOfFrames
#print axioms ProjBridge.Frames.component
#print axioms ProjBridge.Frames.component_res
#print axioms ProjBridge.Frames.coordinates
#print axioms ProjBridge.Frames.toPower
#print axioms ProjBridge.Frames.sends_basis
#print axioms ProjBridge.Frames.iso
#print axioms ProjBridge.ModSheaf.frames
#print axioms ProjBridge.ModSheaf.power
#print axioms ProjBridge.ModSheaf.sections
#print axioms ProjBridge.ModSheaf.sectionAlgebra
#print axioms ProjBridge.ModSheaf.AmpleLine
#print axioms ProjBridge.ModSheaf.AmpleLine.invertible
#print axioms ProjBridge.ModSheaf.AmpleLine.transfer
#print axioms ProjBridge.ModSheaf.power_laws
#print axioms ProjBridge.ModSheaf.sections_eq
#print axioms ProjBridge.ModSheaf.mul_eq
#print axioms ProjBridge.ModSheaf.ample_iff
#print axioms ProjBridge.ModSheaf.iso_sections
#print axioms ProjBridge.Coordinates.valuationLocal
#print axioms ProjBridge.Coordinates.bounded_chart
#print axioms ProjBridge.Coordinates.center
#print axioms ProjBridge.Coordinates.unique_center
#print axioms ProjBridge.Coordinates.bounded_stalk
#print axioms ProjBridge.Presentation.polynomial
#print axioms ProjBridge.Presentation.polynomial_injective
#print axioms ProjBridge.Presentation.entry_polynomial
#print axioms ProjBridge.Presentation.cross_power
#print axioms ProjBridge.Presentation.bounded_at
#print axioms ProjBridge.finite_sections
#print axioms ProjBridge.Coordinates.integral
#print axioms ProjBridge.Coordinates.finite_over_sections
#print axioms ProjBridge.Coordinates.every_ample
#print axioms ProjBridge.Presentation.value
#print axioms ProjBridge.Presentation.value_at
#print axioms ProjBridge.Presentation.value_coord
#print axioms ProjBridge.Presentation.value_locally
#print axioms ProjBridge.Presentation.value_mem
#print axioms ProjBridge.Presentation.value_global
#print axioms ProjBridge.ModSheaf.frobenius_add
#print axioms ProjBridge.ModSheaf.frobeniusMap
#print axioms ProjBridge.ModSheaf.push
#print axioms ProjBridge.ModSheaf.along
#print axioms ProjBridge.ModSheaf.along_apply
#print axioms ProjBridge.ModSheaf.SplitSection
#print axioms ProjBridge.ModSheaf.StableAll
#print axioms ProjBridge.ModSheaf.pushIso
#print axioms ProjBridge.ModSheaf.split_pull
#print axioms ProjBridge.poleSheaf
#print axioms ProjBridge.distinguished
#print axioms ProjBridge.distinguished_ne
#print axioms ProjBridge.pole_invertible
#print axioms ProjBridge.along_distinguished
#print axioms ProjBridge.toSupplied
#print axioms ProjBridge.toSupplied_split
#print axioms ProjBridge.toAtlas
#print axioms ProjBridge.retraction_iff
#print axioms ProjBridge.Presentation.divide
#print axioms ProjBridge.Presentation.restore
#print axioms ProjBridge.Presentation.restore_divide
#print axioms ProjBridge.Presentation.divide_restore
#print axioms ProjBridge.Presentation.poleIso
#print axioms ProjBridge.Presentation.sends_global
#print axioms ProjBridge.ModSheaf.Iso.trans
#print axioms ProjBridge.effective_pair
#print axioms ProjBridge.stable_iff
#print axioms ProjBridge.GloballyFRegular
#print axioms ProjBridge.Coordinates.twisting
#print axioms ProjBridge.Coordinates.twisting_invertible
#print axioms ProjBridge.Coordinates.twisting_ample
#print axioms ProjBridge.Coordinates.for_sheaf
#print axioms ProjBridge.Coordinates.global
#print axioms ProjBridge.Coordinates.global_of_stable
#print axioms ProjBridge.ProjectiveConclusion
#print axioms ProjBridge.Coordinates.conclude
#print axioms ProjBridge.Diagonal.equal_image
#print axioms ProjBridge.Diagonal.avoids
#print axioms ProjBridge.Diagonal.cleared
#print axioms ProjBridge.diagonal_vanish
#print axioms ProjBridge.Coordinates.clear_product
#print axioms ProjBridge.Coordinates.diagonal_eq
#print axioms ProjBridge.Coordinates.separated
#print axioms ProjBridge.ProjectiveEmbeddings
#print axioms ProjBridge.of_embeddings
#print axioms ProjBridge.AtMark
#print axioms ProjBridge.of_local
#print axioms ProjBridge.theorem8_6_projective
#print axioms ProjBridge.theorem8_6_group_projective
#print axioms ProjBridge.Coordinates.residueDomain
#print axioms ProjBridge.Coordinates.residueField
#print axioms ProjBridge.Coordinates.residue
#print axioms ProjBridge.Coordinates.residue_zero
#print axioms ProjBridge.Coordinates.normalize
#print axioms ProjBridge.Coordinates.normalize_one
#print axioms ProjBridge.Coordinates.normalize_zero
#print axioms ProjBridge.Coordinates.factor_chart
#print axioms ProjBridge.Coordinates.localPoint
#print axioms ProjBridge.Coordinates.from_localPoint
#print axioms ProjBridge.Coordinates.chart_range
#print axioms ProjBridge.Coordinates.homogeneous_neighborhood
#print axioms ProjBridge.Coordinates.open_nonzero
#print axioms ProjBridge.Coordinates.chart_continuous
#print axioms ProjBridge.Coordinates.chart_image
#print axioms ProjBridge.Coordinates.chart_open
#print axioms ProjBridge.Coordinates.chart_embedding
#print axioms ProjBridge.Coordinates.FractionAt
#print axioms ProjBridge.Coordinates.denominator
#print axioms ProjBridge.Coordinates.fraction_test
#print axioms ProjBridge.Coordinates.lift_pair
#print axioms ProjBridge.Coordinates.fraction_chart
#print axioms ProjBridge.Coordinates.ring_exists
#print axioms ProjBridge.Coordinates.modelRings
#print axioms ProjBridge.Coordinates.model_mem
#print axioms ProjBridge.Coordinates.modelChart
#print axioms ProjBridge.Coordinates.model_cover
#print axioms ProjBridge.Coordinates.genericPoint
#print axioms ProjBridge.Coordinates.generic_in
#print axioms ProjBridge.Coordinates.model_preirreducible
#print axioms ProjBridge.Coordinates.structureSheaf
#print axioms ProjBridge.Coordinates.modelCover
#print axioms ProjBridge.Coordinates.structure_stalks
#print axioms ProjBridge.Coordinates.structure_point
#print axioms ProjBridge.Coordinates.structure_domain
#print axioms ProjBridge.Coordinates.model_overlaps
#print axioms ProjBridge.normal_iff
#print axioms ProjBridge.ProjectiveIdeal.locus
#print axioms ProjBridge.ProjectiveIdeal.space
#print axioms ProjBridge.ProjectiveIdeal.sheaf
#print axioms ProjBridge.ProjectiveIdeal.cover
#print axioms ProjBridge.ProjectiveIdeal.local_ring
#print axioms ProjBridge.ProjectiveIdeal.apply_model
#print axioms ProjBridge.stalk_injective
#print axioms ProjBridge.Coordinates.model_injective
#print axioms ProjBridge.Coordinates.chart_stalk
#print axioms ProjBridge.Coordinates.model_point
#print axioms ProjBridge.Coordinates.toModel
#print axioms ProjBridge.Coordinates.toModel_stalk
#print axioms ProjBridge.Coordinates.toModel_chart
#print axioms ProjBridge.Coordinates.toModel_surjective
#print axioms ProjBridge.Coordinates.toModel_continuous
#print axioms ProjBridge.Coordinates.toModel_open
#print axioms ProjBridge.Coordinates.toModel_injective
#print axioms ProjBridge.Coordinates.homeomorph
#print axioms ProjBridge.Coordinates.homeomorph_stalk
#print axioms ProjBridge.Coordinates.homeomorph_chart
#print axioms ProjBridge.ProjectiveSpace.locus
#print axioms ProjBridge.ProjectiveSpace.locus_closed
#print axioms ProjBridge.ProjectiveSpace.trim
#print axioms ProjBridge.ProjectiveSpace.pad
#print axioms ProjBridge.ProjectiveSpace.pad_trim
#print axioms ProjBridge.ProjectiveSpace.trim_pad
#print axioms ProjBridge.ProjectiveSpace.reduction
#print axioms ProjBridge.ProjectiveSpace.coordinates
#print axioms ProjBridge.ProjectiveSpace.coordinates_active
#print axioms ProjBridge.ProjectiveSpace.coordinates_inactive
#print axioms ProjBridge.ProjectiveSpace.evaluate
#print axioms ProjBridge.ProjectiveSpace.evaluate_keep
#print axioms ProjBridge.ProjectiveSpace.fraction_iff
#print axioms ProjBridge.ProjectiveSpace.preirreducible
#print axioms ProjBridge.ProjectiveSpace.rings
#print axioms ProjBridge.ProjectiveSpace.sheaf
#print axioms ProjBridge.ProjectiveSpace.germ_iff
#print axioms ProjBridge.ProjectiveSpace.chart
#print axioms ProjBridge.ProjectiveSpace.covers
#print axioms ProjBridge.ProjectiveSpace.cover
#print axioms ProjBridge.ProjectiveSpace.stalks
#print axioms ProjBridge.ProjectiveSpace.chart_point
#print axioms ProjBridge.ProjectiveSpace.chart_domain
#print axioms ProjBridge.ProjectiveSpace.overlaps
#print axioms ProjBridge.Coordinates.hyperplane_presentation
#print axioms ProjBridge.Coordinates.polarMap
#print axioms ProjBridge.Coordinates.generated
#print axioms ProjBridge.Coordinates.coordinate_coeff
#print axioms ProjBridge.Coordinates.polar_evaluation
#print axioms ProjBridge.Coordinates.polar_kernel
#print axioms ProjBridge.Coordinates.homogeneousEquiv
#print axioms ProjBridge.Coordinates.homogeneousEquiv_mk
#print axioms ProjBridge.Coordinates.finite_over_coordinates
#print axioms ProjBridge.Coordinates.identification
#print axioms ProjBridge.Coordinates.image
#print axioms ProjBridge.Coordinates.param
#print axioms ProjBridge.Coordinates.param_point
#print axioms ProjBridge.Coordinates.image_mono
#print axioms ProjBridge.Coordinates.image_eq
#print axioms ProjBridge.Coordinates.image_top
#print axioms ProjBridge.Coordinates.structureEquiv
#print axioms ProjBridge.Coordinates.structure_value
#print axioms ProjBridge.Coordinates.structure_natural
#print axioms ProjBridge.Coordinates.locally_iff
#print axioms ProjBridge.ClosedLoci
#print axioms ProjBridge.closed_loci
#print axioms ProjBridge.ClosedAtMark
#print axioms ProjBridge.theorem8_6_closed
#print axioms ProjBridge.theorem8_6_group_closed
#print axioms ProjBridge.Coordinates.normalized
#print axioms ProjBridge.Coordinates.twists
#print axioms ProjBridge.Coordinates.twistRes
#print axioms ProjBridge.Coordinates.twistMul
#print axioms ProjBridge.Coordinates.twistOne
#print axioms ProjBridge.Coordinates.chart_normalized
#print axioms ProjBridge.Coordinates.fromTwist
#print axioms ProjBridge.Coordinates.numerator
#print axioms ProjBridge.Coordinates.numerator_at
#print axioms ProjBridge.Coordinates.numerator_locally
#print axioms ProjBridge.Coordinates.toTwist
#print axioms ProjBridge.Coordinates.twist_value
#print axioms ProjBridge.Coordinates.from_to
#print axioms ProjBridge.Coordinates.to_from
#print axioms ProjBridge.Coordinates.twistEquiv
#print axioms ProjBridge.Coordinates.twist_natural
#print axioms ProjBridge.Coordinates.twist_multiply
#print axioms ProjBridge.Coordinates.twist_scalar
#print axioms ProjBridge.Coordinates.twist_unit
#print axioms ProjBridge.Power.base_smul
#print axioms ProjBridge.scalar_product
#print axioms ProjBridge.baseMap
#print axioms ProjBridge.base_injective
#print axioms ProjBridge.base_image
#print axioms ProjBridge.ModSheaf.firstDegree
#print axioms ProjBridge.Coordinates.twist_algebra
#print axioms ProjBridge.ProjectiveSpace.reduction_eq
#print axioms ProjBridge.ProjectiveSpace.twist_sections
#print axioms ProjBridge.ProjectiveSpace.coordinateMap
#print axioms ProjBridge.ProjectiveSpace.coordinate_kernel
#print axioms ProjBridge.ProjectiveSpace.coordinateEquiv
#print axioms ProjBridge.ProjectiveSpace.coordinate_range
#print axioms ProjBridge.ProjectiveSpace.coordinate_finite
