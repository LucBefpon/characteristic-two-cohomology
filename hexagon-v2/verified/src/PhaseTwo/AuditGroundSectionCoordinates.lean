import PhaseTwo.Smoke
import PhaseTwo.Average
import PhaseTwo.Defect
import PhaseTwo.Leading
import PhaseTwo.Descent
import PhaseTwo.RigidTangent
import PhaseTwo.RigidLift
import PhaseTwo.RigidWeights
import PhaseTwo.RigidPath
import PhaseTwo.Rigid
import PhaseTwo.Splitting
import PhaseTwo.ClausesCentral
import PhaseTwo.ClausesRegular
import PhaseTwo.AB
import PhaseTwo.GroundSectionTop
import PhaseTwo.GroundSectionLine
import PhaseTwo.FrobeniusAction
import PhaseTwo.FrobeniusActionRings
import PhaseTwo.FrobeniusActionHeight
import PhaseTwo.HeightTransport
import PhaseTwo.HeightDescent
import PhaseTwo.ABReviewCentral
import PhaseTwo.ABReviewScalar
import PhaseTwo.ABReviewLevi
import PhaseTwo.ABReviewSymbol
import PhaseTwo.ABReviewUnique
import PhaseTwo.ABGeometricDetect
import PhaseTwo.ABGeometricAlgebra
import PhaseTwo.ABGeometricConsequences
import PhaseTwo.ABFamilyRigidity
import PhaseTwo.ABFamilyTensor
import PhaseTwo.ABFamilyPieces
import PhaseTwo.ABDegreeSeries
import PhaseTwo.ABDegreeIntersect
import PhaseTwo.ABDegreeSection
import PhaseTwo.ABDegreeLine
import PhaseTwo.ABDegreeProject
import PhaseTwo.ABDegreeRetract
import PhaseTwo.ABDegreeFinite
import PhaseTwo.ABDegreeRational
import PhaseTwo.ABDegreeTransfer
import PhaseTwo.ABDegreeExact
import PhaseTwo.ABDegreeCompatible
import PhaseTwo.ABDegreeCohomology
import PhaseTwo.ABDegreeExt
import PhaseTwo.ABDegreeConjugate
import PhaseTwo.ABDegreeTate
import PhaseTwo.ABDimensionIntegral
import PhaseTwo.ABDimensionTensor
import PhaseTwo.ABDimensionArbitrary
import PhaseTwo.ABDimensionRings
import PhaseTwo.ABDimensionLinear
import PhaseTwo.HeightSubspace
import PhaseTwo.HeightTower
import PhaseTwo.HeightSpecialize
import PhaseTwo.HeightOrbit
import PhaseTwo.HeightTowerAction
import PhaseTwo.HeightRational
import PhaseTwo.HeightConjugateAction
import PhaseTwo.HeightConjugateTorus
import PhaseTwo.HeightConjugateTangent
import PhaseTwo.HeightConjugateData
import PhaseTwo.HeightConjugate
import PhaseTwo.HeightOdd
import PhaseTwo.HeightBound
import PhaseTwo.HeightOrbitBound
import PhaseTwo.HeightGround
import PhaseTwo.HeightTowerStable
import PhaseTwo.HeightConjugateScalar
import PhaseTwo.HeightConjugateSlice
import PhaseTwo.HeightConjugateMaximal
import PhaseTwo.HeightConjugateDimension
import PhaseTwo.HeightConjugatePositive
import PhaseTwo.HeightConjugateReflection
import PhaseTwo.HeightConjugateDatum
import PhaseTwo.HeightConjugateExtension
import PhaseTwo.HeightHigher
import PhaseTwo.HeightLower
import PhaseTwo.HeightAction
import PhaseTwo.HeightUniversal
import PhaseTwo.HeightScalarTower
import PhaseTwo.HeightScalar
import PhaseTwo.HeightClosed
import PhaseTwo.HeightGradedRees
import PhaseTwo.HeightGradedTensor
import PhaseTwo.FrobeniusActionHalf
import PhaseTwo.HeightKernelUntwist
import PhaseTwo.HeightKernelCoefficient
import PhaseTwo.HeightKernelRelative
import PhaseTwo.HeightKernelLower
import PhaseTwo.HeightKernelReduction
import PhaseTwo.HeightKernelStage
import PhaseTwo.HeightKernelStrict
import PhaseTwo.HeightKernelSpace
import PhaseTwo.HeightGradedQuotient
import PhaseTwo.HeightKernelScalar
import PhaseTwo.UpperFieldEigen
import PhaseTwo.UpperFieldExtension
import PhaseTwo.FrobeniusActionImage
import PhaseTwo.FrobeniusActionScalar
import PhaseTwo.FrobeniusActionNatural
import PhaseTwo.FrobeniusActionField
import PhaseTwo.FrobeniusActionExtension
import PhaseTwo.FrobeniusActionTower
import PhaseTwo.FrobeniusActionStable
import PhaseTwo.FrobeniusActionComparison
import PhaseTwo.UpperFieldGeometric
import PhaseTwo.UpperFieldMonoid
import PhaseTwo.UpperFieldModel
import PhaseTwo.UpperFieldTorus
import PhaseTwo.UpperFieldWeight
import PhaseTwo.MonoidFormLattice
import PhaseTwo.MonoidFormLines
import PhaseTwo.MonoidFormBasis
import PhaseTwo.MonoidForm
import PhaseTwo.GroundSectionModel
import PhaseTwo.GroundSectionWeights
import PhaseTwo.GroundSectionRational
import PhaseTwo.GroundSectionChoice
import PhaseTwo.GroundSectionCoordinates

/-! Explicit types and axiom reports for every public declaration. -/
#check @PhaseTwo.retractOnBase
#print axioms PhaseTwo.retractOnBase
#check @PhaseTwo.linearExtension
#print axioms PhaseTwo.linearExtension
#check @PhaseTwo.linearExtension_base
#print axioms PhaseTwo.linearExtension_base
#check @PhaseTwo.part_linearExtension
#print axioms PhaseTwo.part_linearExtension
#check @PhaseTwo.average
#print axioms PhaseTwo.average
#check @PhaseTwo.average_base
#print axioms PhaseTwo.average_base
#check @PhaseTwo.retract_difference
#print axioms PhaseTwo.retract_difference
#check @PhaseTwo.raiseDual
#print axioms PhaseTwo.raiseDual
#check @PhaseTwo.lower_raise
#print axioms PhaseTwo.lower_raise
#check @PhaseTwo.action_raise
#print axioms PhaseTwo.action_raise
#check @PhaseTwo.part_raise
#print axioms PhaseTwo.part_raise
#check @PhaseTwo.linearExtension_action
#print axioms PhaseTwo.linearExtension_action
#check @PhaseTwo.average_action
#print axioms PhaseTwo.average_action
#check @PhaseTwo.leibnizError
#print axioms PhaseTwo.leibnizError
#check @PhaseTwo.leibnizError_comm
#print axioms PhaseTwo.leibnizError_comm
#check @PhaseTwo.error_span
#print axioms PhaseTwo.error_span
#check @PhaseTwo.difference
#print axioms PhaseTwo.difference
#check @PhaseTwo.difference_apply
#print axioms PhaseTwo.difference_apply
#check @PhaseTwo.difference_base
#print axioms PhaseTwo.difference_base
#check @PhaseTwo.difference_mem
#print axioms PhaseTwo.difference_mem
#check @PhaseTwo.error_formula
#print axioms PhaseTwo.error_formula
#check @PhaseTwo.error_mem
#print axioms PhaseTwo.error_mem
#check @PhaseTwo.image_of_difference_zero
#print axioms PhaseTwo.image_of_difference_zero
#check @PhaseTwo.componentValue
#print axioms PhaseTwo.componentValue
#check @PhaseTwo.componentValue_sum
#print axioms PhaseTwo.componentValue_sum
#check @PhaseTwo.component
#print axioms PhaseTwo.component
#check @PhaseTwo.component_on
#print axioms PhaseTwo.component_on
#check @PhaseTwo.proj_mul_hom
#print axioms PhaseTwo.proj_mul_hom
#check @PhaseTwo.graded_leibniz
#print axioms PhaseTwo.graded_leibniz
#check @PhaseTwo.proj_of_degree
#print axioms PhaseTwo.proj_of_degree
#check @PhaseTwo.degree_mul
#print axioms PhaseTwo.degree_mul
#check @PhaseTwo.degree_action
#print axioms PhaseTwo.degree_action
#check @PhaseTwo.proj_action
#print axioms PhaseTwo.proj_action
#check @PhaseTwo.NoRaising
#print axioms PhaseTwo.NoRaising
#check @PhaseTwo.homogeneous_test
#print axioms PhaseTwo.homogeneous_test
#check @PhaseTwo.component_equivariant
#print axioms PhaseTwo.component_equivariant
#check @PhaseTwo.leibniz_of_pure
#print axioms PhaseTwo.leibniz_of_pure
#check @PhaseTwo.component_leibniz
#print axioms PhaseTwo.component_leibniz
#check @PhaseTwo.Raises
#print axioms PhaseTwo.Raises
#check @PhaseTwo.zero_of_approximate
#print axioms PhaseTwo.zero_of_approximate
#check @PhaseTwo.lift_order
#print axioms PhaseTwo.lift_order
#check @PhaseTwo.order_difference
#print axioms PhaseTwo.order_difference
#check @PhaseTwo.degree_span
#print axioms PhaseTwo.degree_span
#check @PhaseTwo.degree_scalar
#print axioms PhaseTwo.degree_scalar
#check @PhaseTwo.symbol_approximation
#print axioms PhaseTwo.symbol_approximation
#check @PhaseTwo.initial_raise
#print axioms PhaseTwo.initial_raise
#check @PhaseTwo.quadratic_raise
#print axioms PhaseTwo.quadratic_raise
#check @PhaseTwo.difference_equivariant
#print axioms PhaseTwo.difference_equivariant
#check @PhaseTwo.descend_of_noRaising
#print axioms PhaseTwo.descend_of_noRaising
#check @PhaseTwo.splitting_of_geometric_rigidity
#print axioms PhaseTwo.splitting_of_geometric_rigidity
#check @PhaseTwo.Rigid.root
#print axioms PhaseTwo.Rigid.root
#check @PhaseTwo.Rigid.root_sq
#print axioms PhaseTwo.Rigid.root_sq
#check @PhaseTwo.Rigid.root_injective
#print axioms PhaseTwo.Rigid.root_injective
#check @PhaseTwo.Rigid.root_all
#print axioms PhaseTwo.Rigid.root_all
#check @PhaseTwo.Rigid.tangent_lift
#print axioms PhaseTwo.Rigid.tangent_lift
#check @PhaseTwo.Rigid.untwistEnd
#print axioms PhaseTwo.Rigid.untwistEnd
#check @PhaseTwo.Rigid.derivation_lift
#print axioms PhaseTwo.Rigid.derivation_lift
#check @PhaseTwo.Rigid.atX
#print axioms PhaseTwo.Rigid.atX
#check @PhaseTwo.Rigid.Lifts
#print axioms PhaseTwo.Rigid.Lifts
#check @PhaseTwo.Rigid.atX_left
#print axioms PhaseTwo.Rigid.atX_left
#check @PhaseTwo.Rigid.atX_right
#print axioms PhaseTwo.Rigid.atX_right
#check @PhaseTwo.Rigid.atX_degree
#print axioms PhaseTwo.Rigid.atX_degree
#check @PhaseTwo.Rigid.exists_lift
#print axioms PhaseTwo.Rigid.exists_lift
#check @PhaseTwo.Rigid.Lifts.stabilizer
#print axioms PhaseTwo.Rigid.Lifts.stabilizer
#check @PhaseTwo.Rigid.Lifts.scales
#print axioms PhaseTwo.Rigid.Lifts.scales
#check @PhaseTwo.Rigid.Lifts.bracket_eq
#print axioms PhaseTwo.Rigid.Lifts.bracket_eq
#check @PhaseTwo.Rigid.Lifts.bracket_fixed
#print axioms PhaseTwo.Rigid.Lifts.bracket_fixed
#check @PhaseTwo.Rigid.Supported
#print axioms PhaseTwo.Rigid.Supported
#check @PhaseTwo.Rigid.Supported.scales
#print axioms PhaseTwo.Rigid.Supported.scales
#check @PhaseTwo.Rigid.Supported.negative
#print axioms PhaseTwo.Rigid.Supported.negative
#check @PhaseTwo.Rigid.torus_restriction
#print axioms PhaseTwo.Rigid.torus_restriction
#check @PhaseTwo.Rigid.separate_degrees
#print axioms PhaseTwo.Rigid.separate_degrees
#check @PhaseTwo.Rigid.separating_torus
#print axioms PhaseTwo.Rigid.separating_torus
#check @PhaseTwo.Rigid.supported_lift
#print axioms PhaseTwo.Rigid.supported_lift
#check @PhaseTwo.Rigid.bracket_zero
#print axioms PhaseTwo.Rigid.bracket_zero
#check @PhaseTwo.Rigid.parameter_linear
#print axioms PhaseTwo.Rigid.parameter_linear
#check @PhaseTwo.Rigid.Integrates
#print axioms PhaseTwo.Rigid.Integrates
#check @PhaseTwo.Rigid.integrates_zero
#print axioms PhaseTwo.Rigid.integrates_zero
#check @PhaseTwo.Rigid.Integrates.add_parameter
#print axioms PhaseTwo.Rigid.Integrates.add_parameter
#check @PhaseTwo.Rigid.Supported.integrates
#print axioms PhaseTwo.Rigid.Supported.integrates
#check @PhaseTwo.Rigid.Integrates.stabilizer_path
#print axioms PhaseTwo.Rigid.Integrates.stabilizer_path
#check @PhaseTwo.Rigid.path_kills
#print axioms PhaseTwo.Rigid.path_kills
#check @PhaseTwo.positive_equivariant_derivation_zero
#print axioms PhaseTwo.positive_equivariant_derivation_zero
#check @PhaseTwo.theoremA_splitting
#print axioms PhaseTwo.theoremA_splitting
#check @PhaseTwo.splitting
#print axioms PhaseTwo.splitting
#check @PhaseTwo.splitting_spec
#print axioms PhaseTwo.splitting_spec
#check @PhaseTwo.splitting_perfect
#print axioms PhaseTwo.splitting_perfect
#check @PhaseTwo.splitting_closed
#print axioms PhaseTwo.splitting_closed
#check @PhaseTwo.splitting_field
#print axioms PhaseTwo.splitting_field
#check @PhaseTwo.splitting_scalar
#print axioms PhaseTwo.splitting_scalar
#check @PhaseTwo.constantRees
#print axioms PhaseTwo.constantRees
#check @PhaseTwo.Clauses.faithfulBaseChange
#print axioms PhaseTwo.Clauses.faithfulBaseChange
#check @PhaseTwo.Clauses.faithfulOfEquiv
#print axioms PhaseTwo.Clauses.faithfulOfEquiv
#check @PhaseTwo.Clauses.coordinateBaseChange
#print axioms PhaseTwo.Clauses.coordinateBaseChange
#check @PhaseTwo.Clauses.centralIsogeny_scalarExtension
#print axioms PhaseTwo.Clauses.centralIsogeny_scalarExtension
#check @PhaseTwo.Clauses.tightClosure
#print axioms PhaseTwo.Clauses.tightClosure
#check @PhaseTwo.Clauses.TightRegular
#print axioms PhaseTwo.Clauses.TightRegular
#check @PhaseTwo.Clauses.avoidsMinimalPrimes_iff
#print axioms PhaseTwo.Clauses.avoidsMinimalPrimes_iff
#check @PhaseTwo.Clauses.splittingAbove
#print axioms PhaseTwo.Clauses.splittingAbove
#check @PhaseTwo.Clauses.tightRegular_of_splittingDomain
#print axioms PhaseTwo.Clauses.tightRegular_of_splittingDomain
#check @PhaseTwo.Clauses.theoremA_tightRegular
#print axioms PhaseTwo.Clauses.theoremA_tightRegular
#check @PhaseTwo.theoremA
#print axioms PhaseTwo.theoremA
#check @PhaseTwo.theoremA_central
#print axioms PhaseTwo.theoremA_central
#check @PhaseTwo.splitting_levi
#print axioms PhaseTwo.splitting_levi
#check @PhaseTwo.theoremA_levi
#print axioms PhaseTwo.theoremA_levi
#check @PhaseTwo.theoremB
#print axioms PhaseTwo.theoremB
#check @PhaseTwo.GroundSection.Eigen
#print axioms PhaseTwo.GroundSection.Eigen
#check @PhaseTwo.GroundSection.at_one
#print axioms PhaseTwo.GroundSection.at_one
#check @PhaseTwo.GroundSection.top_zero
#print axioms PhaseTwo.GroundSection.top_zero
#check @PhaseTwo.GroundSection.at_one_injective
#print axioms PhaseTwo.GroundSection.at_one_injective
#check @PhaseTwo.GroundSection.normalized
#print axioms PhaseTwo.GroundSection.normalized
#check @PhaseTwo.GroundSection.Top
#print axioms PhaseTwo.GroundSection.Top
#check @PhaseTwo.GroundSection.top
#print axioms PhaseTwo.GroundSection.top
#check @PhaseTwo.GroundSection.Top.layer
#print axioms PhaseTwo.GroundSection.Top.layer
#check @PhaseTwo.GroundSection.Top.single_eq
#print axioms PhaseTwo.GroundSection.Top.single_eq
#check @PhaseTwo.GroundSection.Top.smul
#print axioms PhaseTwo.GroundSection.Top.smul
#check @PhaseTwo.GroundSection.Top.sub
#print axioms PhaseTwo.GroundSection.Top.sub
#check @PhaseTwo.GroundSection.Top.unique
#print axioms PhaseTwo.GroundSection.Top.unique
#check @PhaseTwo.GroundSection.Top.one
#print axioms PhaseTwo.GroundSection.Top.one
#check @PhaseTwo.GroundSection.Top.product
#print axioms PhaseTwo.GroundSection.Top.product
#check @PhaseTwo.GroundSection.Top.mul
#print axioms PhaseTwo.GroundSection.Top.mul
#check @PhaseTwo.FrobeniusAction.twist_id
#print axioms PhaseTwo.FrobeniusAction.twist_id
#check @PhaseTwo.FrobeniusAction.twist_comp
#print axioms PhaseTwo.FrobeniusAction.twist_comp
#check @PhaseTwo.FrobeniusAction.dual_square
#print axioms PhaseTwo.FrobeniusAction.dual_square
#check @PhaseTwo.FrobeniusAction.dual_action
#print axioms PhaseTwo.FrobeniusAction.dual_action
#check @PhaseTwo.FrobeniusAction.stable_iff
#print axioms PhaseTwo.FrobeniusAction.stable_iff
#check @PhaseTwo.FrobeniusAction.equivariant_iff
#print axioms PhaseTwo.FrobeniusAction.equivariant_iff
#check @PhaseTwo.FrobeniusAction.over_iff
#print axioms PhaseTwo.FrobeniusAction.over_iff
#check @PhaseTwo.FrobeniusAction.bar
#print axioms PhaseTwo.FrobeniusAction.bar
#check @PhaseTwo.FrobeniusAction.tate
#print axioms PhaseTwo.FrobeniusAction.tate
#check @PhaseTwo.FrobeniusAction.derived
#print axioms PhaseTwo.FrobeniusAction.derived
#check @PhaseTwo.FrobeniusAction.bar_factor
#print axioms PhaseTwo.FrobeniusAction.bar_factor
#check @PhaseTwo.FrobeniusAction.tate_factor
#print axioms PhaseTwo.FrobeniusAction.tate_factor
#check @PhaseTwo.FrobeniusAction.derived_factor
#print axioms PhaseTwo.FrobeniusAction.derived_factor
#check @PhaseTwo.FrobeniusAction.bar_to_derived
#print axioms PhaseTwo.FrobeniusAction.bar_to_derived
#check @PhaseTwo.FrobeniusAction.derived_to_bar
#print axioms PhaseTwo.FrobeniusAction.derived_to_bar
#check @PhaseTwo.FrobeniusAction.splitting_forward
#print axioms PhaseTwo.FrobeniusAction.splitting_forward
#check @PhaseTwo.FrobeniusAction.splitting_backward
#print axioms PhaseTwo.FrobeniusAction.splitting_backward
#check @PhaseTwo.FrobeniusAction.bar_over
#print axioms PhaseTwo.FrobeniusAction.bar_over
#check @PhaseTwo.FrobeniusAction.tate_over
#print axioms PhaseTwo.FrobeniusAction.tate_over
#check @PhaseTwo.FrobeniusAction.derived_over
#print axioms PhaseTwo.FrobeniusAction.derived_over
#check @PhaseTwo.FrobeniusAction.height_greatest
#print axioms PhaseTwo.FrobeniusAction.height_greatest
#check @PhaseTwo.FrobeniusAction.derived_height
#print axioms PhaseTwo.FrobeniusAction.derived_height
#check @PhaseTwo.FrobeniusAction.bar_height
#print axioms PhaseTwo.FrobeniusAction.bar_height
#check @PhaseTwo.FrobeniusAction.tate_height
#print axioms PhaseTwo.FrobeniusAction.tate_height
#check @PhaseTwo.FrobeniusAction.derived_eig
#print axioms PhaseTwo.FrobeniusAction.derived_eig
#check @PhaseTwo.FrobeniusAction.tate_eig
#print axioms PhaseTwo.FrobeniusAction.tate_eig
#check @PhaseTwo.HeightField.transport
#print axioms PhaseTwo.HeightField.transport
#check @PhaseTwo.HeightField.transport_ground
#print axioms PhaseTwo.HeightField.transport_ground
#check @PhaseTwo.HeightField.transport_algebraMap
#print axioms PhaseTwo.HeightField.transport_algebraMap
#check @PhaseTwo.HeightField.transport_smul
#print axioms PhaseTwo.HeightField.transport_smul
#check @PhaseTwo.HeightField.pairMap
#print axioms PhaseTwo.HeightField.pairMap
#check @PhaseTwo.HeightField.pairMap_tmul
#print axioms PhaseTwo.HeightField.pairMap_tmul
#check @PhaseTwo.HeightField.ground_scale
#print axioms PhaseTwo.HeightField.ground_scale
#check @PhaseTwo.HeightField.transport_sum
#print axioms PhaseTwo.HeightField.transport_sum
#check @PhaseTwo.HeightField.part_sum
#print axioms PhaseTwo.HeightField.part_sum
#check @PhaseTwo.HeightField.local_zero
#print axioms PhaseTwo.HeightField.local_zero
#check @PhaseTwo.HeightField.annihilate
#print axioms PhaseTwo.HeightField.annihilate
#check @PhaseTwo.HeightField.descend
#print axioms PhaseTwo.HeightField.descend
#check @PhaseTwo.ABReview.Centralizes
#print axioms PhaseTwo.ABReview.Centralizes
#check @PhaseTwo.ABReview.IsCentralizer
#print axioms PhaseTwo.ABReview.IsCentralizer
#check @PhaseTwo.ABReview.centralizes_of_universal
#print axioms PhaseTwo.ABReview.centralizes_of_universal
#check @PhaseTwo.ABReview.centralizes_of_injective
#print axioms PhaseTwo.ABReview.centralizes_of_injective
#check @PhaseTwo.ABReview.IsCentralizer.closed
#print axioms PhaseTwo.ABReview.IsCentralizer.closed
#check @PhaseTwo.ABReview.centralizes_at_points
#print axioms PhaseTwo.ABReview.centralizes_at_points
#check @PhaseTwo.ABReview.closed_scalar
#print axioms PhaseTwo.ABReview.closed_scalar
#check @PhaseTwo.ABReview.centralizes_scalar
#print axioms PhaseTwo.ABReview.centralizes_scalar
#check @PhaseTwo.ABReview.IsCentralizer.scalar
#print axioms PhaseTwo.ABReview.IsCentralizer.scalar
#check @PhaseTwo.ABReview.TorusSubgroup
#print axioms PhaseTwo.ABReview.TorusSubgroup
#check @PhaseTwo.ABReview.torus_in_group
#print axioms PhaseTwo.ABReview.torus_in_group
#check @PhaseTwo.ABReview.IsCentralizer.levi
#print axioms PhaseTwo.ABReview.IsCentralizer.levi
#check @PhaseTwo.ABReview.IsCentralizer.geometric
#print axioms PhaseTwo.ABReview.IsCentralizer.geometric
#check @PhaseTwo.ABReview.restriction
#print axioms PhaseTwo.ABReview.restriction
#check @PhaseTwo.ABReview.HasSymbol
#print axioms PhaseTwo.ABReview.HasSymbol
#check @PhaseTwo.ABReview.residue
#print axioms PhaseTwo.ABReview.residue
#check @PhaseTwo.ABReview.residue_over
#print axioms PhaseTwo.ABReview.residue_over
#check @PhaseTwo.ABReview.lift_over
#print axioms PhaseTwo.ABReview.lift_over
#check @PhaseTwo.ABReview.HasSymbol.unique
#print axioms PhaseTwo.ABReview.HasSymbol.unique
#check @PhaseTwo.ABReview.hasSymbol_residue
#print axioms PhaseTwo.ABReview.hasSymbol_residue
#check @PhaseTwo.ABReview.unique_lift
#print axioms PhaseTwo.ABReview.unique_lift
#check @PhaseTwo.ABReview.unique_restriction
#print axioms PhaseTwo.ABReview.unique_restriction
#check @PhaseTwo.ABReview.self_levi
#print axioms PhaseTwo.ABReview.self_levi
#check @PhaseTwo.ABReview.splitting_iff
#print axioms PhaseTwo.ABReview.splitting_iff
#check @PhaseTwo.ABReview.splitting_bijective
#print axioms PhaseTwo.ABReview.splitting_bijective
#check @PhaseTwo.ABGeometric.points
#print axioms PhaseTwo.ABGeometric.points
#check @PhaseTwo.ABGeometric.extract
#print axioms PhaseTwo.ABGeometric.extract
#check @PhaseTwo.ABGeometric.detect
#print axioms PhaseTwo.ABGeometric.detect
#check @PhaseTwo.ABGeometric.specialize_map
#print axioms PhaseTwo.ABGeometric.specialize_map
#check @PhaseTwo.ABGeometric.test_iff
#print axioms PhaseTwo.ABGeometric.test_iff
#check @PhaseTwo.ABGeometric.equivariant_tests
#print axioms PhaseTwo.ABGeometric.equivariant_tests
#check @PhaseTwo.ABGeometric.equivariant_iff
#print axioms PhaseTwo.ABGeometric.equivariant_iff
#check @PhaseTwo.ABGeometric.specialize_along
#print axioms PhaseTwo.ABGeometric.specialize_along
#check @PhaseTwo.ABGeometric.along_test
#print axioms PhaseTwo.ABGeometric.along_test
#check @PhaseTwo.ABGeometric.over_equivariant
#print axioms PhaseTwo.ABGeometric.over_equivariant
#check @PhaseTwo.ABGeometric.over_iff
#print axioms PhaseTwo.ABGeometric.over_iff
#check @PhaseTwo.ABGeometric.splitting_iff
#print axioms PhaseTwo.ABGeometric.splitting_iff
#check @PhaseTwo.ABGeometric.factorization
#print axioms PhaseTwo.ABGeometric.factorization
#check @PhaseTwo.ABFamily.extend_leibniz
#print axioms PhaseTwo.ABFamily.extend_leibniz
#check @PhaseTwo.ABFamily.no_raising
#print axioms PhaseTwo.ABFamily.no_raising
#check @PhaseTwo.ABFamily.expansion
#print axioms PhaseTwo.ABFamily.expansion
#check @PhaseTwo.ABFamily.slice_mul
#print axioms PhaseTwo.ABFamily.slice_mul
#check @PhaseTwo.ABFamily.mem_iff
#print axioms PhaseTwo.ABFamily.mem_iff
#check @PhaseTwo.ABFamily.piece_iff
#print axioms PhaseTwo.ABFamily.piece_iff
#check @PhaseTwo.ABFamily.ideal_extension
#print axioms PhaseTwo.ABFamily.ideal_extension
#check @PhaseTwo.ABFamily.congr_slice
#print axioms PhaseTwo.ABFamily.congr_slice
#check @PhaseTwo.ABDegree.Link
#print axioms PhaseTwo.ABDegree.Link
#check @PhaseTwo.ABDegree.Series
#print axioms PhaseTwo.ABDegree.Series
#check @PhaseTwo.ABDegree.series_induction
#print axioms PhaseTwo.ABDegree.series_induction
#check @PhaseTwo.ABDegree.Series.trans
#print axioms PhaseTwo.ABDegree.Series.trans
#check @PhaseTwo.ABDegree.Series.le
#print axioms PhaseTwo.ABDegree.Series.le
#check @PhaseTwo.ABDegree.Series.stable
#print axioms PhaseTwo.ABDegree.Series.stable
#check @PhaseTwo.ABDegree.Occurs
#print axioms PhaseTwo.ABDegree.Occurs
#check @PhaseTwo.ABDegree.first_step
#print axioms PhaseTwo.ABDegree.first_step
#check @PhaseTwo.ABDegree.Link.intersect
#print axioms PhaseTwo.ABDegree.Link.intersect
#check @PhaseTwo.ABDegree.Series.intersect
#print axioms PhaseTwo.ABDegree.Series.intersect
#check @PhaseTwo.ABDegree.Series.cut
#print axioms PhaseTwo.ABDegree.Series.cut
#check @PhaseTwo.ABDegree.Section
#print axioms PhaseTwo.ABDegree.Section
#check @PhaseTwo.ABDegree.Section.link
#print axioms PhaseTwo.ABDegree.Section.link
#check @PhaseTwo.ABDegree.Section.vanishes_off
#print axioms PhaseTwo.ABDegree.Section.vanishes_off
#check @PhaseTwo.ABDegree.Section.eval_proj
#print axioms PhaseTwo.ABDegree.Section.eval_proj
#check @PhaseTwo.ABDegree.Section.top_eval
#print axioms PhaseTwo.ABDegree.Section.top_eval
#check @PhaseTwo.ABDegree.section_exists
#print axioms PhaseTwo.ABDegree.section_exists
#check @PhaseTwo.ABDegree.Section.atOne
#print axioms PhaseTwo.ABDegree.Section.atOne
#check @PhaseTwo.ABDegree.Section.normalized
#print axioms PhaseTwo.ABDegree.Section.normalized
#check @PhaseTwo.ABDegree.Section.proj_line
#print axioms PhaseTwo.ABDegree.Section.proj_line
#check @PhaseTwo.ABDegree.Section.extend_matrix
#print axioms PhaseTwo.ABDegree.Section.extend_matrix
#check @PhaseTwo.ABDegree.Retracts
#print axioms PhaseTwo.ABDegree.Retracts
#check @PhaseTwo.ABDegree.Retracts.stable
#print axioms PhaseTwo.ABDegree.Retracts.stable
#check @PhaseTwo.ABDegree.Adapted
#print axioms PhaseTwo.ABDegree.Adapted
#check @PhaseTwo.ABDegree.Retracts.functional
#print axioms PhaseTwo.ABDegree.Retracts.functional
#check @PhaseTwo.ABDegree.Retracts.adapted
#print axioms PhaseTwo.ABDegree.Retracts.adapted
#check @PhaseTwo.ABDegree.stable_kernel
#print axioms PhaseTwo.ABDegree.stable_kernel
#check @PhaseTwo.ABDegree.Retracts.intersect
#print axioms PhaseTwo.ABDegree.Retracts.intersect
#check @PhaseTwo.ABDegree.Retracts.link
#print axioms PhaseTwo.ABDegree.Retracts.link
#check @PhaseTwo.ABDegree.Retracts.descend
#print axioms PhaseTwo.ABDegree.Retracts.descend
#check @PhaseTwo.ABDegree.Retracts.series
#print axioms PhaseTwo.ABDegree.Retracts.series
#check @PhaseTwo.ABDegree.common_stage
#print axioms PhaseTwo.ABDegree.common_stage
#check @PhaseTwo.ABDegree.stage_series
#print axioms PhaseTwo.ABDegree.stage_series
#check @PhaseTwo.ABDegree.Series.filtration
#print axioms PhaseTwo.ABDegree.Series.filtration
#check @PhaseTwo.ABDegree.algebra_sub
#print axioms PhaseTwo.ABDegree.algebra_sub
#check @PhaseTwo.ABDegree.FiniteGood
#print axioms PhaseTwo.ABDegree.FiniteGood
#check @PhaseTwo.ABDegree.Series.finiteGood
#print axioms PhaseTwo.ABDegree.Series.finiteGood
#check @PhaseTwo.ABDegree.Retracts.finite_series
#print axioms PhaseTwo.ABDegree.Retracts.finite_series
#check @PhaseTwo.ABDegree.Retracts.finiteGood
#print axioms PhaseTwo.ABDegree.Retracts.finiteGood
#check @PhaseTwo.ABDegree.Link.preimage
#print axioms PhaseTwo.ABDegree.Link.preimage
#check @PhaseTwo.ABDegree.Series.preimage
#print axioms PhaseTwo.ABDegree.Series.preimage
#check @PhaseTwo.ABDegree.induced
#print axioms PhaseTwo.ABDegree.induced
#check @PhaseTwo.ABDegree.induced_subtype
#print axioms PhaseTwo.ABDegree.induced_subtype
#check @PhaseTwo.ABDegree.induced_points
#print axioms PhaseTwo.ABDegree.induced_points
#check @PhaseTwo.ABDegree.Series.subtype
#print axioms PhaseTwo.ABDegree.Series.subtype
#check @PhaseTwo.ABDegree.FiniteRestriction
#print axioms PhaseTwo.ABDegree.FiniteRestriction
#check @PhaseTwo.ABDegree.onto_scalar
#print axioms PhaseTwo.ABDegree.onto_scalar
#check @PhaseTwo.ABDegree.induced_restriction
#print axioms PhaseTwo.ABDegree.induced_restriction
#check @PhaseTwo.ABDegree.series_kernel
#print axioms PhaseTwo.ABDegree.series_kernel
#check @PhaseTwo.ABDegree.exact_of_series
#print axioms PhaseTwo.ABDegree.exact_of_series
#check @PhaseTwo.ABDegree.retracts_kernel
#print axioms PhaseTwo.ABDegree.retracts_kernel
#check @PhaseTwo.ABDegree.onto_piece
#print axioms PhaseTwo.ABDegree.onto_piece
#check @PhaseTwo.ABDegree.compatible
#print axioms PhaseTwo.ABDegree.compatible
#check @PhaseTwo.ABDegree.piece
#print axioms PhaseTwo.ABDegree.piece
#check @PhaseTwo.ABDegree.projector
#print axioms PhaseTwo.ABDegree.projector
#check @PhaseTwo.ABDegree.projector_mem
#print axioms PhaseTwo.ABDegree.projector_mem
#check @PhaseTwo.ABDegree.projector_fixes
#print axioms PhaseTwo.ABDegree.projector_fixes
#check @PhaseTwo.ABDegree.restriction
#print axioms PhaseTwo.ABDegree.restriction
#check @PhaseTwo.ABDegree.restriction_apply
#print axioms PhaseTwo.ABDegree.restriction_apply
#check @PhaseTwo.ABDegree.pull_projector
#print axioms PhaseTwo.ABDegree.pull_projector
#check @PhaseTwo.ABDegree.projector_act
#print axioms PhaseTwo.ABDegree.projector_act
#check @PhaseTwo.ABDegree.retract_ext
#print axioms PhaseTwo.ABDegree.retract_ext
#check @PhaseTwo.ABDegree.retract_along
#print axioms PhaseTwo.ABDegree.retract_along
#check @PhaseTwo.ABDegree.finite_piece
#print axioms PhaseTwo.ABDegree.finite_piece
#check @PhaseTwo.ABDegree.theoremB_degree
#print axioms PhaseTwo.ABDegree.theoremB_degree
#check @PhaseTwo.ABDegree.conjugate
#print axioms PhaseTwo.ABDegree.conjugate
#check @PhaseTwo.ABDegree.conjugate_apply
#print axioms PhaseTwo.ABDegree.conjugate_apply
#check @PhaseTwo.ABDegree.Retracts.conjugate_top
#print axioms PhaseTwo.ABDegree.Retracts.conjugate_top
#check @PhaseTwo.ABDegree.finite_image
#print axioms PhaseTwo.ABDegree.finite_image
#check @PhaseTwo.ABDegree.move
#print axioms PhaseTwo.ABDegree.move
#check @PhaseTwo.ABDegree.tatePiece
#print axioms PhaseTwo.ABDegree.tatePiece
#check @PhaseTwo.ABDegree.tateProjector
#print axioms PhaseTwo.ABDegree.tateProjector
#check @PhaseTwo.ABDegree.retract_tate
#print axioms PhaseTwo.ABDegree.retract_tate
#check @PhaseTwo.ABDegree.finite_tatePiece
#print axioms PhaseTwo.ABDegree.finite_tatePiece
#check @PhaseTwo.ABDegree.pull_move
#print axioms PhaseTwo.ABDegree.pull_move
#check @PhaseTwo.ABDegree.pull_tateProjector
#print axioms PhaseTwo.ABDegree.pull_tateProjector
#check @PhaseTwo.ABDegree.pull_tatePiece
#print axioms PhaseTwo.ABDegree.pull_tatePiece
#check @PhaseTwo.ABDegree.tateRestriction
#print axioms PhaseTwo.ABDegree.tateRestriction
#check @PhaseTwo.ABDegree.theoremB_tateDegree
#print axioms PhaseTwo.ABDegree.theoremB_tateDegree
#check @PhaseTwo.ABDimension.lift_chain
#print axioms PhaseTwo.ABDimension.lift_chain
#check @PhaseTwo.ABDimension.integral_dimension
#print axioms PhaseTwo.ABDimension.integral_dimension
#check @PhaseTwo.ABDimension.finite_dimension
#print axioms PhaseTwo.ABDimension.finite_dimension
#check @PhaseTwo.ABDimension.algebraic_dimension
#print axioms PhaseTwo.ABDimension.algebraic_dimension
#check @PhaseTwo.ABDimension.polynomial_dimension
#print axioms PhaseTwo.ABDimension.polynomial_dimension
#check @PhaseTwo.ABDimension.normalized_dimension
#print axioms PhaseTwo.ABDimension.normalized_dimension
#check @PhaseTwo.ABDimension.closed_base_dimension
#print axioms PhaseTwo.ABDimension.closed_base_dimension
#check @PhaseTwo.ABDimension.closed_target_dimension
#print axioms PhaseTwo.ABDimension.closed_target_dimension
#check @PhaseTwo.ABDimension.scalar_dimension
#print axioms PhaseTwo.ABDimension.scalar_dimension
#check @PhaseTwo.ABDimension.tate_scalar
#print axioms PhaseTwo.ABDimension.tate_scalar
#check @PhaseTwo.ABDimension.ext_scalar
#print axioms PhaseTwo.ABDimension.ext_scalar
#check @PhaseTwo.ABDimension.tate_dimension
#print axioms PhaseTwo.ABDimension.tate_dimension
#check @PhaseTwo.ABDimension.ext_dimension
#print axioms PhaseTwo.ABDimension.ext_dimension
#check @PhaseTwo.ABDimension.bar_dimension
#print axioms PhaseTwo.ABDimension.bar_dimension
#check @PhaseTwo.ABDimension.dimension_independent
#print axioms PhaseTwo.ABDimension.dimension_independent
#check @PhaseTwo.ABDimension.injective_subtype
#print axioms PhaseTwo.ABDimension.injective_subtype
#check @PhaseTwo.ABDimension.restrict_base
#print axioms PhaseTwo.ABDimension.restrict_base
#check @PhaseTwo.ABDimension.restrict_base_tmul
#print axioms PhaseTwo.ABDimension.restrict_base_tmul
#check @PhaseTwo.ABDimension.descend_finite
#print axioms PhaseTwo.ABDimension.descend_finite
#check @PhaseTwo.ABDimension.finrank_scalar
#print axioms PhaseTwo.ABDimension.finrank_scalar
#check @PhaseTwo.HeightField.ground
#print axioms PhaseTwo.HeightField.ground
#check @PhaseTwo.HeightField.extendSpace
#print axioms PhaseTwo.HeightField.extendSpace
#check @PhaseTwo.HeightField.mem_extendSpace
#print axioms PhaseTwo.HeightField.mem_extendSpace
#check @PhaseTwo.HeightField.mem_ground
#print axioms PhaseTwo.HeightField.mem_ground
#check @PhaseTwo.HeightField.mem_ground_extend
#print axioms PhaseTwo.HeightField.mem_ground_extend
#check @PhaseTwo.HeightField.ground_extend
#print axioms PhaseTwo.HeightField.ground_extend
#check @PhaseTwo.HeightField.extend_le
#print axioms PhaseTwo.HeightField.extend_le
#check @PhaseTwo.HeightField.extends_space
#print axioms PhaseTwo.HeightField.extends_space
#check @PhaseTwo.HeightField.restrictSpace
#print axioms PhaseTwo.HeightField.restrictSpace
#check @PhaseTwo.HeightField.restrictSpace_tmul
#print axioms PhaseTwo.HeightField.restrictSpace_tmul
#check @PhaseTwo.HeightField.compare
#print axioms PhaseTwo.HeightField.compare
#check @PhaseTwo.HeightField.compare_ground
#print axioms PhaseTwo.HeightField.compare_ground
#check @PhaseTwo.HeightField.intermediate
#print axioms PhaseTwo.HeightField.intermediate
#check @PhaseTwo.HeightField.intermediate_ground
#print axioms PhaseTwo.HeightField.intermediate_ground
#check @PhaseTwo.HeightField.intermediate_extends
#print axioms PhaseTwo.HeightField.intermediate_extends
#check @PhaseTwo.HeightField.compare_tmul
#print axioms PhaseTwo.HeightField.compare_tmul
#check @PhaseTwo.HeightField.extend_tower
#print axioms PhaseTwo.HeightField.extend_tower
#check @PhaseTwo.HeightField.intermediate_coeff
#print axioms PhaseTwo.HeightField.intermediate_coeff
#check @PhaseTwo.HeightField.pointOver
#print axioms PhaseTwo.HeightField.pointOver
#check @PhaseTwo.HeightField.pointOver_tmul
#print axioms PhaseTwo.HeightField.pointOver_tmul
#check @PhaseTwo.HeightField.pointOver_scalar
#print axioms PhaseTwo.HeightField.pointOver_scalar
#check @PhaseTwo.HeightField.transportedEval
#print axioms PhaseTwo.HeightField.transportedEval
#check @PhaseTwo.HeightField.transportedEval_tmul
#print axioms PhaseTwo.HeightField.transportedEval_tmul
#check @PhaseTwo.HeightField.transportedEval_smul
#print axioms PhaseTwo.HeightField.transportedEval_smul
#check @PhaseTwo.HeightField.transportedEval_ground
#print axioms PhaseTwo.HeightField.transportedEval_ground
#check @PhaseTwo.HeightField.test_transport
#print axioms PhaseTwo.HeightField.test_transport
#check @PhaseTwo.HeightField.pointOver_transfer
#print axioms PhaseTwo.HeightField.pointOver_transfer
#check @PhaseTwo.HeightField.transport_point
#print axioms PhaseTwo.HeightField.transport_point
#check @PhaseTwo.HeightField.moved
#print axioms PhaseTwo.HeightField.moved
#check @PhaseTwo.HeightField.moved_mem
#print axioms PhaseTwo.HeightField.moved_mem
#check @PhaseTwo.HeightField.test_mem
#print axioms PhaseTwo.HeightField.test_mem
#check @PhaseTwo.HeightField.moved_stable
#print axioms PhaseTwo.HeightField.moved_stable
#check @PhaseTwo.HeightField.project
#print axioms PhaseTwo.HeightField.project
#check @PhaseTwo.HeightField.project_eval
#print axioms PhaseTwo.HeightField.project_eval
#check @PhaseTwo.HeightField.elevate
#print axioms PhaseTwo.HeightField.elevate
#check @PhaseTwo.HeightField.project_elevate
#print axioms PhaseTwo.HeightField.project_elevate
#check @PhaseTwo.HeightField.compare_coaction
#print axioms PhaseTwo.HeightField.compare_coaction
#check @PhaseTwo.HeightField.compare_simple
#print axioms PhaseTwo.HeightField.compare_simple
#check @PhaseTwo.HeightField.compare_action
#print axioms PhaseTwo.HeightField.compare_action
#check @PhaseTwo.HeightField.compare_slice
#print axioms PhaseTwo.HeightField.compare_slice
#check @PhaseTwo.HeightField.compare_elevate
#print axioms PhaseTwo.HeightField.compare_elevate
#check @PhaseTwo.HeightField.upperDual
#print axioms PhaseTwo.HeightField.upperDual
#check @PhaseTwo.HeightField.upperDual_apply
#print axioms PhaseTwo.HeightField.upperDual_apply
#check @PhaseTwo.HeightField.upper_action
#print axioms PhaseTwo.HeightField.upper_action
#check @PhaseTwo.HeightField.ground_stable
#print axioms PhaseTwo.HeightField.ground_stable
#check @PhaseTwo.HeightField.extended_stable
#print axioms PhaseTwo.HeightField.extended_stable
#check @PhaseTwo.HeightConjugate.Move
#print axioms PhaseTwo.HeightConjugate.Move
#check @PhaseTwo.HeightConjugate.Move.symm
#print axioms PhaseTwo.HeightConjugate.Move.symm
#check @PhaseTwo.HeightConjugate.Move.closed
#print axioms PhaseTwo.HeightConjugate.Move.closed
#check @PhaseTwo.HeightConjugate.Move.homeo
#print axioms PhaseTwo.HeightConjugate.Move.homeo
#check @PhaseTwo.HeightConjugate.Move.mem_sub
#print axioms PhaseTwo.HeightConjugate.Move.mem_sub
#check @PhaseTwo.HeightConjugate.transfer_inverse
#print axioms PhaseTwo.HeightConjugate.transfer_inverse
#check @PhaseTwo.HeightConjugate.action
#print axioms PhaseTwo.HeightConjugate.action
#check @PhaseTwo.HeightConjugate.unitMap
#print axioms PhaseTwo.HeightConjugate.unitMap
#check @PhaseTwo.HeightConjugate.torusMap
#print axioms PhaseTwo.HeightConjugate.torusMap
#check @PhaseTwo.HeightConjugate.character_map
#print axioms PhaseTwo.HeightConjugate.character_map
#check @PhaseTwo.HeightConjugate.cocharacter_map
#print axioms PhaseTwo.HeightConjugate.cocharacter_map
#check @PhaseTwo.HeightConjugate.Move.chart
#print axioms PhaseTwo.HeightConjugate.Move.chart
#check @PhaseTwo.HeightConjugate.Move.chart_map
#print axioms PhaseTwo.HeightConjugate.Move.chart_map
#check @PhaseTwo.HeightConjugate.Move.chart_range
#print axioms PhaseTwo.HeightConjugate.Move.chart_range
#check @PhaseTwo.HeightConjugate.Move.torus
#print axioms PhaseTwo.HeightConjugate.Move.torus
#check @PhaseTwo.HeightConjugate.Move.torus_range
#print axioms PhaseTwo.HeightConjugate.Move.torus_range
#check @PhaseTwo.HeightConjugate.Move.maximal
#print axioms PhaseTwo.HeightConjugate.Move.maximal
#check @PhaseTwo.HeightConjugate.Move.flag
#print axioms PhaseTwo.HeightConjugate.Move.flag
#check @PhaseTwo.HeightConjugate.Move.flag_chart
#print axioms PhaseTwo.HeightConjugate.Move.flag_chart
#check @PhaseTwo.HeightConjugate.Move.flag_plus
#print axioms PhaseTwo.HeightConjugate.Move.flag_plus
#check @PhaseTwo.HeightConjugate.Move.flag_minus
#print axioms PhaseTwo.HeightConjugate.Move.flag_minus
#check @PhaseTwo.HeightConjugate.Move.counit
#print axioms PhaseTwo.HeightConjugate.Move.counit
#check @PhaseTwo.HeightConjugate.Move.covector
#print axioms PhaseTwo.HeightConjugate.Move.covector
#check @PhaseTwo.HeightConjugate.Move.covector_eval
#print axioms PhaseTwo.HeightConjugate.Move.covector_eval
#check @PhaseTwo.HeightConjugate.Move.tangent
#print axioms PhaseTwo.HeightConjugate.Move.tangent
#check @PhaseTwo.HeightConjugate.Move.tangent_eval
#print axioms PhaseTwo.HeightConjugate.Move.tangent_eval
#check @PhaseTwo.HeightConjugate.Move.tangent_inverse
#print axioms PhaseTwo.HeightConjugate.Move.tangent_inverse
#check @PhaseTwo.HeightConjugate.Move.bijective
#print axioms PhaseTwo.HeightConjugate.Move.bijective
#check @PhaseTwo.HeightConjugate.Move.tangent_zero
#print axioms PhaseTwo.HeightConjugate.Move.tangent_zero
#check @PhaseTwo.HeightConjugate.Move.tangent_smul
#print axioms PhaseTwo.HeightConjugate.Move.tangent_smul
#check @PhaseTwo.HeightConjugate.Move.tangent_sub
#print axioms PhaseTwo.HeightConjugate.Move.tangent_sub
#check @PhaseTwo.HeightConjugate.Move.conjugate_pull
#print axioms PhaseTwo.HeightConjugate.Move.conjugate_pull
#check @PhaseTwo.HeightConjugate.Move.tangent_ad
#print axioms PhaseTwo.HeightConjugate.Move.tangent_ad
#check @PhaseTwo.HeightConjugate.Move.positive
#print axioms PhaseTwo.HeightConjugate.Move.positive
#check @PhaseTwo.HeightConjugate.Move.reflection
#print axioms PhaseTwo.HeightConjugate.Move.reflection
#check @PhaseTwo.HeightConjugate.Move.longest
#print axioms PhaseTwo.HeightConjugate.Move.longest
#check @PhaseTwo.HeightConjugate.Move.data
#print axioms PhaseTwo.HeightConjugate.Move.data
#check @PhaseTwo.HeightConjugate.Move.cocharacter_at
#print axioms PhaseTwo.HeightConjugate.Move.cocharacter_at
#check @PhaseTwo.HeightConjugate.Move.align
#print axioms PhaseTwo.HeightConjugate.Move.align
#check @PhaseTwo.HeightConjugate.exists_conjugator
#print axioms PhaseTwo.HeightConjugate.exists_conjugator
#check @PhaseTwo.HeightField.toral
#print axioms PhaseTwo.HeightField.toral
#check @PhaseTwo.HeightField.transfer_comp
#print axioms PhaseTwo.HeightField.transfer_comp
#check @PhaseTwo.HeightField.Torsion
#print axioms PhaseTwo.HeightField.Torsion
#check @PhaseTwo.HeightField.torsion_cocharacter
#print axioms PhaseTwo.HeightField.torsion_cocharacter
#check @PhaseTwo.HeightField.torsion_zpow
#print axioms PhaseTwo.HeightField.torsion_zpow
#check @PhaseTwo.HeightField.match_odd
#print axioms PhaseTwo.HeightField.match_odd
#check @PhaseTwo.HeightField.bound_of_torsion
#print axioms PhaseTwo.HeightField.bound_of_torsion
#check @PhaseTwo.HeightField.low
#print axioms PhaseTwo.HeightField.low
#check @PhaseTwo.HeightField.low_of_torsion
#print axioms PhaseTwo.HeightField.low_of_torsion
#check @PhaseTwo.HeightField.aligned_weight
#print axioms PhaseTwo.HeightField.aligned_weight
#check @PhaseTwo.HeightField.aligned_vector
#print axioms PhaseTwo.HeightField.aligned_vector
#check @PhaseTwo.HeightField.aligned_moved
#print axioms PhaseTwo.HeightField.aligned_moved
#check @PhaseTwo.HeightField.local_moved
#print axioms PhaseTwo.HeightField.local_moved
#check @PhaseTwo.HeightField.local_coefficients
#print axioms PhaseTwo.HeightField.local_coefficients
#check @PhaseTwo.HeightField.stages
#print axioms PhaseTwo.HeightField.stages
#check @PhaseTwo.HeightField.mem_stages
#print axioms PhaseTwo.HeightField.mem_stages
#check @PhaseTwo.HeightField.stages_stable
#print axioms PhaseTwo.HeightField.stages_stable
#check @PhaseTwo.HeightField.stages_scalar
#print axioms PhaseTwo.HeightField.stages_scalar
#check @PhaseTwo.HeightField.stages_unique
#print axioms PhaseTwo.HeightField.stages_unique
#check @PhaseTwo.HeightField.stages_greatest
#print axioms PhaseTwo.HeightField.stages_greatest
#check @PhaseTwo.HeightField.stable_test
#print axioms PhaseTwo.HeightField.stable_test
#check @PhaseTwo.HeightField.compare_subspace
#print axioms PhaseTwo.HeightField.compare_subspace
#check @PhaseTwo.HeightField.tower_stable
#print axioms PhaseTwo.HeightField.tower_stable
#check @PhaseTwo.HeightConjugate.extendPoint
#print axioms PhaseTwo.HeightConjugate.extendPoint
#check @PhaseTwo.HeightConjugate.extendPoint_eq
#print axioms PhaseTwo.HeightConjugate.extendPoint_eq
#check @PhaseTwo.HeightConjugate.extendPoint_inv
#print axioms PhaseTwo.HeightConjugate.extendPoint_inv
#check @PhaseTwo.HeightConjugate.extendUnits
#print axioms PhaseTwo.HeightConjugate.extendUnits
#check @PhaseTwo.HeightConjugate.extendTorusPoint
#print axioms PhaseTwo.HeightConjugate.extendTorusPoint
#check @PhaseTwo.HeightConjugate.extend_character
#print axioms PhaseTwo.HeightConjugate.extend_character
#check @PhaseTwo.HeightConjugate.extend_cocharacter
#print axioms PhaseTwo.HeightConjugate.extend_cocharacter
#check @PhaseTwo.HeightConjugate.scalar
#print axioms PhaseTwo.HeightConjugate.scalar
#check @PhaseTwo.HeightConjugate.scalar_closed
#print axioms PhaseTwo.HeightConjugate.scalar_closed
#check @PhaseTwo.HeightConjugate.scalar_restrict
#print axioms PhaseTwo.HeightConjugate.scalar_restrict
#check @PhaseTwo.HeightConjugate.scalar_torus
#print axioms PhaseTwo.HeightConjugate.scalar_torus
#check @PhaseTwo.HeightConjugate.scalar_ground
#print axioms PhaseTwo.HeightConjugate.scalar_ground
#check @PhaseTwo.HeightConjugate.scalar_base
#print axioms PhaseTwo.HeightConjugate.scalar_base
#check @PhaseTwo.HeightConjugate.extend_chart
#print axioms PhaseTwo.HeightConjugate.extend_chart
#check @PhaseTwo.HeightConjugate.conjugate_extend
#print axioms PhaseTwo.HeightConjugate.conjugate_extend
#check @PhaseTwo.HeightConjugate.slice
#print axioms PhaseTwo.HeightConjugate.slice
#check @PhaseTwo.HeightConjugate.slice_eval
#print axioms PhaseTwo.HeightConjugate.slice_eval
#check @PhaseTwo.HeightConjugate.slice_zero
#print axioms PhaseTwo.HeightConjugate.slice_zero
#check @PhaseTwo.HeightConjugate.slice_ne
#print axioms PhaseTwo.HeightConjugate.slice_ne
#check @PhaseTwo.HeightConjugate.slice_ad
#print axioms PhaseTwo.HeightConjugate.slice_ad
#check @PhaseTwo.HeightConjugate.slice_weight
#print axioms PhaseTwo.HeightConjugate.slice_weight
#check @PhaseTwo.HeightConjugate.detect
#print axioms PhaseTwo.HeightConjugate.detect
#check @PhaseTwo.HeightConjugate.scalar_maximal
#print axioms PhaseTwo.HeightConjugate.scalar_maximal
#check @PhaseTwo.HeightConjugate.scalar_pair
#print axioms PhaseTwo.HeightConjugate.scalar_pair
#check @PhaseTwo.HeightConjugate.restrictLie
#print axioms PhaseTwo.HeightConjugate.restrictLie
#check @PhaseTwo.HeightConjugate.restrictLie_eval
#print axioms PhaseTwo.HeightConjugate.restrictLie_eval
#check @PhaseTwo.HeightConjugate.extend_derivation
#print axioms PhaseTwo.HeightConjugate.extend_derivation
#check @PhaseTwo.HeightConjugate.restrictLie_bijective
#print axioms PhaseTwo.HeightConjugate.restrictLie_bijective
#check @PhaseTwo.HeightConjugate.lie_dimension
#print axioms PhaseTwo.HeightConjugate.lie_dimension
#check @PhaseTwo.HeightConjugate.extendedFlag
#print axioms PhaseTwo.HeightConjugate.extendedFlag
#check @PhaseTwo.HeightConjugate.half_le
#print axioms PhaseTwo.HeightConjugate.half_le
#check @PhaseTwo.HeightConjugate.roots_subset
#print axioms PhaseTwo.HeightConjugate.roots_subset
#check @PhaseTwo.HeightConjugate.roots_eq
#print axioms PhaseTwo.HeightConjugate.roots_eq
#check @PhaseTwo.HeightConjugate.reflect
#print axioms PhaseTwo.HeightConjugate.reflect
#check @PhaseTwo.HeightConjugate.reflect_map
#print axioms PhaseTwo.HeightConjugate.reflect_map
#check @PhaseTwo.HeightConjugate.specialize
#print axioms PhaseTwo.HeightConjugate.specialize
#check @PhaseTwo.HeightConjugate.specialize_reflection
#print axioms PhaseTwo.HeightConjugate.specialize_reflection
#check @PhaseTwo.HeightConjugate.specialize_conjugate
#print axioms PhaseTwo.HeightConjugate.specialize_conjugate
#check @PhaseTwo.HeightConjugate.reflection_test
#print axioms PhaseTwo.HeightConjugate.reflection_test
#check @PhaseTwo.HeightConjugate.reflected_hom
#print axioms PhaseTwo.HeightConjugate.reflected_hom
#check @PhaseTwo.HeightConjugate.extended_positive
#print axioms PhaseTwo.HeightConjugate.extended_positive
#check @PhaseTwo.HeightConjugate.extended_reflection
#print axioms PhaseTwo.HeightConjugate.extended_reflection
#check @PhaseTwo.HeightConjugate.extended_longest
#print axioms PhaseTwo.HeightConjugate.extended_longest
#check @PhaseTwo.HeightConjugate.extendedData
#print axioms PhaseTwo.HeightConjugate.extendedData
#check @PhaseTwo.HeightConjugate.extended_cocharacter
#print axioms PhaseTwo.HeightConjugate.extended_cocharacter
#check @PhaseTwo.HeightConjugate.align_extension
#print axioms PhaseTwo.HeightConjugate.align_extension
#check @PhaseTwo.HeightConjugate.tower_point
#print axioms PhaseTwo.HeightConjugate.tower_point
#check @PhaseTwo.HeightConjugate.joint_extension
#print axioms PhaseTwo.HeightConjugate.joint_extension
#check @PhaseTwo.HeightConjugate.extension
#print axioms PhaseTwo.HeightConjugate.extension
#check @PhaseTwo.HeightField.units_pow
#print axioms PhaseTwo.HeightField.units_pow
#check @PhaseTwo.HeightField.bound_extension
#print axioms PhaseTwo.HeightField.bound_extension
#check @PhaseTwo.HeightField.higher_weight
#print axioms PhaseTwo.HeightField.higher_weight
#check @PhaseTwo.HeightField.higher_vector
#print axioms PhaseTwo.HeightField.higher_vector
#check @PhaseTwo.HeightField.higher_span
#print axioms PhaseTwo.HeightField.higher_span
#check @PhaseTwo.HeightField.higher
#print axioms PhaseTwo.HeightField.higher
#check @PhaseTwo.HeightField.intermediate_part_smul
#print axioms PhaseTwo.HeightField.intermediate_part_smul
#check @PhaseTwo.HeightField.lower_weight
#print axioms PhaseTwo.HeightField.lower_weight
#check @PhaseTwo.HeightField.lower_vector
#print axioms PhaseTwo.HeightField.lower_vector
#check @PhaseTwo.HeightField.lower
#print axioms PhaseTwo.HeightField.lower
#check @PhaseTwo.HeightField.geometric_change
#print axioms PhaseTwo.HeightField.geometric_change
#check @PhaseTwo.HeightField.rho
#print axioms PhaseTwo.HeightField.rho
#check @PhaseTwo.HeightField.rho_one
#print axioms PhaseTwo.HeightField.rho_one
#check @PhaseTwo.HeightField.restrict_value
#print axioms PhaseTwo.HeightField.restrict_value
#check @PhaseTwo.HeightField.action
#print axioms PhaseTwo.HeightField.action
#check @PhaseTwo.HeightField.action_scalar
#print axioms PhaseTwo.HeightField.action_scalar
#check @PhaseTwo.HeightField.Realizes
#print axioms PhaseTwo.HeightField.Realizes
#check @PhaseTwo.HeightField.realizes_stages
#print axioms PhaseTwo.HeightField.realizes_stages
#check @PhaseTwo.HeightField.increasing_ext
#print axioms PhaseTwo.HeightField.increasing_ext
#check @PhaseTwo.HeightField.Realizes.eq_stages
#print axioms PhaseTwo.HeightField.Realizes.eq_stages
#check @PhaseTwo.HeightField.exists_unique
#print axioms PhaseTwo.HeightField.exists_unique
#check @PhaseTwo.HeightField.height
#print axioms PhaseTwo.HeightField.height
#check @PhaseTwo.HeightField.height_spec
#print axioms PhaseTwo.HeightField.height_spec
#check @PhaseTwo.HeightField.height_space
#print axioms PhaseTwo.HeightField.height_space
#check @PhaseTwo.HeightField.mem_height
#print axioms PhaseTwo.HeightField.mem_height
#check @PhaseTwo.HeightField.height_stable
#print axioms PhaseTwo.HeightField.height_stable
#check @PhaseTwo.HeightField.compose
#print axioms PhaseTwo.HeightField.compose
#check @PhaseTwo.HeightField.extend_comp
#print axioms PhaseTwo.HeightField.extend_comp
#check @PhaseTwo.HeightField.compose_tensor
#print axioms PhaseTwo.HeightField.compose_tensor
#check @PhaseTwo.HeightField.compose_action
#print axioms PhaseTwo.HeightField.compose_action
#check @PhaseTwo.HeightField.along_intertwines
#print axioms PhaseTwo.HeightField.along_intertwines
#check @PhaseTwo.HeightField.along_height
#print axioms PhaseTwo.HeightField.along_height
#check @PhaseTwo.HeightField.extend_injective
#print axioms PhaseTwo.HeightField.extend_injective
#check @PhaseTwo.HeightField.height_scalar
#print axioms PhaseTwo.HeightField.height_scalar
#check @PhaseTwo.HeightField.height_part
#print axioms PhaseTwo.HeightField.height_part
#check @PhaseTwo.HeightField.height_original
#print axioms PhaseTwo.HeightField.height_original
#check @PhaseTwo.HeightField.unitHom
#print axioms PhaseTwo.HeightField.unitHom
#check @PhaseTwo.HeightField.unitIso
#print axioms PhaseTwo.HeightField.unitIso
#check @PhaseTwo.HeightField.self_extends
#print axioms PhaseTwo.HeightField.self_extends
#check @PhaseTwo.HeightField.self_action
#print axioms PhaseTwo.HeightField.self_action
#check @PhaseTwo.HeightField.self_intertwines
#print axioms PhaseTwo.HeightField.self_intertwines
#check @PhaseTwo.HeightField.height_closed
#print axioms PhaseTwo.HeightField.height_closed
#check @PhaseTwo.HeightGraded.Base
#print axioms PhaseTwo.HeightGraded.Base
#check @PhaseTwo.HeightGraded.Base.mem_iff
#print axioms PhaseTwo.HeightGraded.Base.mem_iff
#check @PhaseTwo.HeightGraded.Base.mem
#print axioms PhaseTwo.HeightGraded.Base.mem
#check @PhaseTwo.HeightGraded.Base.part_mem
#print axioms PhaseTwo.HeightGraded.Base.part_mem
#check @PhaseTwo.HeightGraded.Base.image_mem
#print axioms PhaseTwo.HeightGraded.Base.image_mem
#check @PhaseTwo.HeightGraded.Base.reesMap
#print axioms PhaseTwo.HeightGraded.Base.reesMap
#check @PhaseTwo.HeightGraded.Base.coeff
#print axioms PhaseTwo.HeightGraded.Base.coeff
#check @PhaseTwo.HeightGraded.Base.reesMap_incl
#print axioms PhaseTwo.HeightGraded.Base.reesMap_incl
#check @PhaseTwo.HeightGraded.Base.rees_extends
#print axioms PhaseTwo.HeightGraded.Base.rees_extends
#check @PhaseTwo.HeightGraded.Stable
#print axioms PhaseTwo.HeightGraded.Stable
#check @PhaseTwo.HeightGraded.tensor_induction
#print axioms PhaseTwo.HeightGraded.tensor_induction
#check @PhaseTwo.HeightGraded.tensor_mul
#print axioms PhaseTwo.HeightGraded.tensor_mul
#check @PhaseTwo.HeightField.half
#print axioms PhaseTwo.HeightField.half
#check @PhaseTwo.HeightField.half_space
#print axioms PhaseTwo.HeightField.half_space
#check @PhaseTwo.HeightField.half_stable
#print axioms PhaseTwo.HeightField.half_stable
#check @PhaseTwo.HeightField.half_preserves
#print axioms PhaseTwo.HeightField.half_preserves
#check @PhaseTwo.HeightField.half_base
#print axioms PhaseTwo.HeightField.half_base
#check @PhaseTwo.HeightKernel.along_factor
#print axioms PhaseTwo.HeightKernel.along_factor
#check @PhaseTwo.HeightKernel.along_act
#print axioms PhaseTwo.HeightKernel.along_act
#check @PhaseTwo.HeightKernel.untwist_along
#print axioms PhaseTwo.HeightKernel.untwist_along
#check @PhaseTwo.HeightKernel.height_along
#print axioms PhaseTwo.HeightKernel.height_along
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
#check @PhaseTwo.HeightGraded.part_linear
#print axioms PhaseTwo.HeightGraded.part_linear
#check @PhaseTwo.HeightGraded.Base.rees_part
#print axioms PhaseTwo.HeightGraded.Base.rees_part
#check @PhaseTwo.HeightGraded.Base.shift_map
#print axioms PhaseTwo.HeightGraded.Base.shift_map
#check @PhaseTwo.HeightGraded.Base.shift_iff
#print axioms PhaseTwo.HeightGraded.Base.shift_iff
#check @PhaseTwo.HeightGraded.Base.theta
#print axioms PhaseTwo.HeightGraded.Base.theta
#check @PhaseTwo.HeightGraded.Base.theta_proj
#print axioms PhaseTwo.HeightGraded.Base.theta_proj
#check @PhaseTwo.HeightGraded.Base.extends_theta
#print axioms PhaseTwo.HeightGraded.Base.extends_theta
#check @PhaseTwo.HeightGraded.Base.theta_term
#print axioms PhaseTwo.HeightGraded.Base.theta_term
#check @PhaseTwo.HeightGraded.Base.theta_component
#print axioms PhaseTwo.HeightGraded.Base.theta_component
#check @PhaseTwo.HeightGraded.Base.part_component
#print axioms PhaseTwo.HeightGraded.Base.part_component
#check @PhaseTwo.HeightGraded.Base.part_term
#print axioms PhaseTwo.HeightGraded.Base.part_term
#check @PhaseTwo.HeightKernel.extend_inter
#print axioms PhaseTwo.HeightKernel.extend_inter
#check @PhaseTwo.HeightKernel.extend_image
#print axioms PhaseTwo.HeightKernel.extend_image
#check @PhaseTwo.HeightKernel.extend_kernel
#print axioms PhaseTwo.HeightKernel.extend_kernel
#check @PhaseTwo.HeightKernel.along_scalar
#print axioms PhaseTwo.HeightKernel.along_scalar
#check @PhaseTwo.UpperField.invariants_iff
#print axioms PhaseTwo.UpperField.invariants_iff
#check @PhaseTwo.UpperField.along_act
#print axioms PhaseTwo.UpperField.along_act
#check @PhaseTwo.UpperField.eigen_points
#print axioms PhaseTwo.UpperField.eigen_points
#check @PhaseTwo.UpperField.invariants_points
#print axioms PhaseTwo.UpperField.invariants_points
#check @PhaseTwo.UpperField.eigen_part
#print axioms PhaseTwo.UpperField.eigen_part
#check @PhaseTwo.UpperField.invariant_spaces
#print axioms PhaseTwo.UpperField.invariant_spaces
#check @PhaseTwo.UpperField.invariant_iff
#print axioms PhaseTwo.UpperField.invariant_iff
#check @PhaseTwo.UpperField.restrict
#print axioms PhaseTwo.UpperField.restrict
#check @PhaseTwo.UpperField.restrict_val
#print axioms PhaseTwo.UpperField.restrict_val
#check @PhaseTwo.UpperField.extends_restrict
#print axioms PhaseTwo.UpperField.extends_restrict
#check @PhaseTwo.UpperField.tensor_restrict
#print axioms PhaseTwo.UpperField.tensor_restrict
#check @PhaseTwo.FrobeniusAction.double_injective
#print axioms PhaseTwo.FrobeniusAction.double_injective
#check @PhaseTwo.FrobeniusAction.compatible_comul
#print axioms PhaseTwo.FrobeniusAction.compatible_comul
#check @PhaseTwo.FrobeniusAction.image_equiv
#print axioms PhaseTwo.FrobeniusAction.image_equiv
#check @PhaseTwo.FrobeniusAction.image_iso
#print axioms PhaseTwo.FrobeniusAction.image_iso
#check @PhaseTwo.FrobeniusAction.cancel
#print axioms PhaseTwo.FrobeniusAction.cancel
#check @PhaseTwo.FrobeniusAction.scalar_injective
#print axioms PhaseTwo.FrobeniusAction.scalar_injective
#check @PhaseTwo.FrobeniusAction.scalar_image
#print axioms PhaseTwo.FrobeniusAction.scalar_image
#check @PhaseTwo.FrobeniusAction.baseIso
#print axioms PhaseTwo.FrobeniusAction.baseIso
#check @PhaseTwo.FrobeniusAction.baseIso_comp
#print axioms PhaseTwo.FrobeniusAction.baseIso_comp
#check @PhaseTwo.FrobeniusAction.baseIso_pull
#print axioms PhaseTwo.FrobeniusAction.baseIso_pull
#check @PhaseTwo.FrobeniusAction.baseIso_gen
#print axioms PhaseTwo.FrobeniusAction.baseIso_gen
#check @PhaseTwo.FrobeniusAction.frobenius_natural
#print axioms PhaseTwo.FrobeniusAction.frobenius_natural
#check @PhaseTwo.FrobeniusAction.baseIso_unique
#print axioms PhaseTwo.FrobeniusAction.baseIso_unique
#check @PhaseTwo.FrobeniusAction.baseIso_point
#print axioms PhaseTwo.FrobeniusAction.baseIso_point
#check @PhaseTwo.FrobeniusAction.baseIso_natural
#print axioms PhaseTwo.FrobeniusAction.baseIso_natural
#check @PhaseTwo.FrobeniusAction.change
#print axioms PhaseTwo.FrobeniusAction.change
#check @PhaseTwo.FrobeniusAction.change_tmul
#print axioms PhaseTwo.FrobeniusAction.change_tmul
#check @PhaseTwo.FrobeniusAction.change_gen
#print axioms PhaseTwo.FrobeniusAction.change_gen
#check @PhaseTwo.FrobeniusAction.change_square
#print axioms PhaseTwo.FrobeniusAction.change_square
#check @PhaseTwo.FrobeniusAction.change_iff
#print axioms PhaseTwo.FrobeniusAction.change_iff
#check @PhaseTwo.FrobeniusAction.change_point
#print axioms PhaseTwo.FrobeniusAction.change_point
#check @PhaseTwo.FrobeniusAction.derived_change
#print axioms PhaseTwo.FrobeniusAction.derived_change
#check @PhaseTwo.FrobeniusAction.bar_change
#print axioms PhaseTwo.FrobeniusAction.bar_change
#check @PhaseTwo.FrobeniusAction.tate_change
#print axioms PhaseTwo.FrobeniusAction.tate_change
#check @PhaseTwo.FrobeniusAction.scalar_comp
#print axioms PhaseTwo.FrobeniusAction.scalar_comp
#check @PhaseTwo.FrobeniusAction.baseIso_tower
#print axioms PhaseTwo.FrobeniusAction.baseIso_tower
#check @PhaseTwo.FrobeniusAction.transported
#print axioms PhaseTwo.FrobeniusAction.transported
#check @PhaseTwo.FrobeniusAction.upper_action
#print axioms PhaseTwo.FrobeniusAction.upper_action
#check @PhaseTwo.FrobeniusAction.ground_stable
#print axioms PhaseTwo.FrobeniusAction.ground_stable
#check @PhaseTwo.FrobeniusAction.extended_stable
#print axioms PhaseTwo.FrobeniusAction.extended_stable
#check @PhaseTwo.FrobeniusAction.height_ground_stable
#print axioms PhaseTwo.FrobeniusAction.height_ground_stable
#check @PhaseTwo.FrobeniusAction.along_factor
#print axioms PhaseTwo.FrobeniusAction.along_factor
#check @PhaseTwo.FrobeniusAction.factor_unique
#print axioms PhaseTwo.FrobeniusAction.factor_unique
#check @PhaseTwo.FrobeniusAction.graded
#print axioms PhaseTwo.FrobeniusAction.graded
#check @PhaseTwo.FrobeniusAction.orderSum
#print axioms PhaseTwo.FrobeniusAction.orderSum
#check @PhaseTwo.FrobeniusAction.cone
#print axioms PhaseTwo.FrobeniusAction.cone
#check @PhaseTwo.FrobeniusAction.involution
#print axioms PhaseTwo.FrobeniusAction.involution
#check @PhaseTwo.FrobeniusAction.graded_factor
#print axioms PhaseTwo.FrobeniusAction.graded_factor
#check @PhaseTwo.FrobeniusAction.orderSum_factor
#print axioms PhaseTwo.FrobeniusAction.orderSum_factor
#check @PhaseTwo.FrobeniusAction.cone_factor
#print axioms PhaseTwo.FrobeniusAction.cone_factor
#check @PhaseTwo.FrobeniusAction.involution_factor
#print axioms PhaseTwo.FrobeniusAction.involution_factor
#check @PhaseTwo.UpperField.Upper
#print axioms PhaseTwo.UpperField.Upper
#check @PhaseTwo.UpperField.Geometric
#print axioms PhaseTwo.UpperField.Geometric
#check @PhaseTwo.UpperField.geometric
#print axioms PhaseTwo.UpperField.geometric
#check @PhaseTwo.UpperField.Geometric.ordinary
#print axioms PhaseTwo.UpperField.Geometric.ordinary
#check @PhaseTwo.UpperField.upper_geometric
#print axioms PhaseTwo.UpperField.upper_geometric
#check @PhaseTwo.UpperField.untwist
#print axioms PhaseTwo.UpperField.untwist
#check @PhaseTwo.UpperField.untwist_scalar
#print axioms PhaseTwo.UpperField.untwist_scalar
#check @PhaseTwo.UpperField.coeffSquare
#print axioms PhaseTwo.UpperField.coeffSquare
#check @PhaseTwo.UpperField.coeffSquare_apply
#print axioms PhaseTwo.UpperField.coeffSquare_apply
#check @PhaseTwo.UpperField.coeffSquare_scalar
#print axioms PhaseTwo.UpperField.coeffSquare_scalar
#check @PhaseTwo.UpperField.retwist
#print axioms PhaseTwo.UpperField.retwist
#check @PhaseTwo.UpperField.retwist_coeff
#print axioms PhaseTwo.UpperField.retwist_coeff
#check @PhaseTwo.UpperField.model
#print axioms PhaseTwo.UpperField.model
#check @PhaseTwo.UpperField.model_coeff
#print axioms PhaseTwo.UpperField.model_coeff
#check @PhaseTwo.UpperField.model_weight
#print axioms PhaseTwo.UpperField.model_weight
#check @PhaseTwo.UpperField.form
#print axioms PhaseTwo.UpperField.form
#check @PhaseTwo.UpperField.form_extends
#print axioms PhaseTwo.UpperField.form_extends
#check @PhaseTwo.UpperField.tensor
#print axioms PhaseTwo.UpperField.tensor
#check @PhaseTwo.UpperField.tensor_tmul
#print axioms PhaseTwo.UpperField.tensor_tmul
#check @PhaseTwo.UpperField.vector
#print axioms PhaseTwo.UpperField.vector
#check @PhaseTwo.UpperField.vector_val
#print axioms PhaseTwo.UpperField.vector_val
#check @PhaseTwo.UpperField.form_coeff
#print axioms PhaseTwo.UpperField.form_coeff
#check @PhaseTwo.UpperField.form_weight
#print axioms PhaseTwo.UpperField.form_weight
#check @PhaseTwo.UpperField.Weight
#print axioms PhaseTwo.UpperField.Weight
#check @PhaseTwo.UpperField.weight_test
#print axioms PhaseTwo.UpperField.weight_test
#check @PhaseTwo.UpperField.squared
#print axioms PhaseTwo.UpperField.squared
#check @PhaseTwo.UpperField.squared_eval
#print axioms PhaseTwo.UpperField.squared_eval
#check @PhaseTwo.UpperField.squared_surjective
#print axioms PhaseTwo.UpperField.squared_surjective
#check @PhaseTwo.UpperField.Matches
#print axioms PhaseTwo.UpperField.Matches
#check @PhaseTwo.UpperField.weight_model
#print axioms PhaseTwo.UpperField.weight_model
#check @PhaseTwo.UpperField.weight_form
#print axioms PhaseTwo.UpperField.weight_form
#check @PhaseTwo.MonoidForm.differences
#print axioms PhaseTwo.MonoidForm.differences
#check @PhaseTwo.MonoidForm.graph_split
#print axioms PhaseTwo.MonoidForm.graph_split
#check @PhaseTwo.MonoidForm.multiplicative_choice
#print axioms PhaseTwo.MonoidForm.multiplicative_choice
#check @PhaseTwo.MonoidForm.Realized
#print axioms PhaseTwo.MonoidForm.Realized
#check @PhaseTwo.MonoidForm.realized_zero
#print axioms PhaseTwo.MonoidForm.realized_zero
#check @PhaseTwo.MonoidForm.realized_add
#print axioms PhaseTwo.MonoidForm.realized_add
#check @PhaseTwo.MonoidForm.scalar_smul
#print axioms PhaseTwo.MonoidForm.scalar_smul
#check @PhaseTwo.MonoidForm.ratio
#print axioms PhaseTwo.MonoidForm.ratio
#check @PhaseTwo.MonoidForm.generators
#print axioms PhaseTwo.MonoidForm.generators
#check @PhaseTwo.MonoidForm.basis
#print axioms PhaseTwo.MonoidForm.basis
#check @PhaseTwo.MonoidForm.coefficient
#print axioms PhaseTwo.MonoidForm.coefficient
#check @PhaseTwo.MonoidForm.injective
#print axioms PhaseTwo.MonoidForm.injective
#check @PhaseTwo.MonoidForm.surjective
#print axioms PhaseTwo.MonoidForm.surjective
#check @PhaseTwo.MonoidForm.split
#print axioms PhaseTwo.MonoidForm.split
#check @PhaseTwo.GroundSection.Model
#print axioms PhaseTwo.GroundSection.Model
#check @PhaseTwo.GroundSection.value
#print axioms PhaseTwo.GroundSection.value
#check @PhaseTwo.GroundSection.value_apply
#print axioms PhaseTwo.GroundSection.value_apply
#check @PhaseTwo.GroundSection.value_point
#print axioms PhaseTwo.GroundSection.value_point
#check @PhaseTwo.GroundSection.value_ne
#print axioms PhaseTwo.GroundSection.value_ne
#check @PhaseTwo.GroundSection.eigen_cartan
#print axioms PhaseTwo.GroundSection.eigen_cartan
#check @PhaseTwo.GroundSection.eigen_torus
#print axioms PhaseTwo.GroundSection.eigen_torus
#check @PhaseTwo.GroundSection.eigen_part_cartan
#print axioms PhaseTwo.GroundSection.eigen_part_cartan
#check @PhaseTwo.GroundSection.extract_weight
#print axioms PhaseTwo.GroundSection.extract_weight
#check @PhaseTwo.GroundSection.extract_top
#print axioms PhaseTwo.GroundSection.extract_top
#check @PhaseTwo.GroundSection.Represents
#print axioms PhaseTwo.GroundSection.Represents
#check @PhaseTwo.GroundSection.represents_zero
#print axioms PhaseTwo.GroundSection.represents_zero
#check @PhaseTwo.GroundSection.represents_add
#print axioms PhaseTwo.GroundSection.represents_add
#check @PhaseTwo.GroundSection.scale_top
#print axioms PhaseTwo.GroundSection.scale_top
#check @PhaseTwo.GroundSection.ratio
#print axioms PhaseTwo.GroundSection.ratio
#check @PhaseTwo.GroundSection.represents_scale
#print axioms PhaseTwo.GroundSection.represents_scale
#check @PhaseTwo.GroundSection.simultaneous
#print axioms PhaseTwo.GroundSection.simultaneous
#check @PhaseTwo.GroundSection.Normalization
#print axioms PhaseTwo.GroundSection.Normalization
#check @PhaseTwo.GroundSection.normalization
#print axioms PhaseTwo.GroundSection.normalization
#check @PhaseTwo.GroundSection.Normalization.scale
#print axioms PhaseTwo.GroundSection.Normalization.scale
#check @PhaseTwo.GroundSection.Normalization.nonzero
#print axioms PhaseTwo.GroundSection.Normalization.nonzero
#check @PhaseTwo.GroundSection.Normalization.scale_zero
#print axioms PhaseTwo.GroundSection.Normalization.scale_zero
#check @PhaseTwo.GroundSection.Normalization.scale_add
#print axioms PhaseTwo.GroundSection.Normalization.scale_add
#check @PhaseTwo.GroundSection.Normalization.coordinate
#print axioms PhaseTwo.GroundSection.Normalization.coordinate
#check @PhaseTwo.GroundSection.Normalization.coord
#print axioms PhaseTwo.GroundSection.Normalization.coord
#check @Rev59.Release.EvaluationBase
#print axioms Rev59.Release.EvaluationBase
#check @Rev59.Release.theoremA_core_arbitrary_field
#print axioms Rev59.Release.theoremA_core_arbitrary_field
#check @Rev59.Release.theoremA_natural
#print axioms Rev59.Release.theoremA_natural
#check @Rev59.Release.theoremA_strong_F_regular_algClosed
#print axioms Rev59.Release.theoremA_strong_F_regular_algClosed
#check @Rev59.Release.theoremA_central_isogeny
#print axioms Rev59.Release.theoremA_central_isogeny
#check @Rev59.Overlay.theoremA_levi_splitting_compat_field
#print axioms Rev59.Overlay.theoremA_levi_splitting_compat_field
#check @Rev59.Release.WeightsPackage
#print axioms Rev59.Release.WeightsPackage
#check @Rev59.Release.CanonicalPackage
#print axioms Rev59.Release.CanonicalPackage
#check @Rev59.Release.theoremB_core_algClosed
#print axioms Rev59.Release.theoremB_core_algClosed
#check @LeviCheck.leviGoodRestriction
#print axioms LeviCheck.leviGoodRestriction
#check @LeviCheck.theoremA_levi_factorization_field
#print axioms LeviCheck.theoremA_levi_factorization_field
#check @LeviCheck.theoremA_levi_surjective_field
#print axioms LeviCheck.theoremA_levi_surjective_field
#check @LeviCheck.theoremA_levi_images_field
#print axioms LeviCheck.theoremA_levi_images_field
#check @LeviCheck.theoremB_levi_good_kernel
#print axioms LeviCheck.theoremB_levi_good_kernel
#check @LeviCheck.theoremB_levi_rational
#print axioms LeviCheck.theoremB_levi_rational
#check @CharTwo.Extension.ConstantRees.IsSplitting
#print axioms CharTwo.Extension.ConstantRees.IsSplitting
#check @CharTwo.Extension.ConstantRees.IsSplitting.descend
#print axioms CharTwo.Extension.ConstantRees.IsSplitting.descend
#check @CharTwo.Extension.Splitting.canonicalSplittingAlgClosed_spec
#print axioms CharTwo.Extension.Splitting.canonicalSplittingAlgClosed_spec
