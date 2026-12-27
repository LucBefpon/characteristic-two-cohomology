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
import PhaseTwo.FieldTest
import PhaseTwo.FieldTestMap
import PhaseTwo.FieldTestAway
import PhaseTwo.FieldTestDominant
import PhaseTwo.KernelFieldOrbit
import PhaseTwo.OrbitFieldIdeal
import PhaseTwo.OrbitModel
import PhaseTwo.OrbitFieldModel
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
import PhaseTwo.HeightRational
import PhaseTwo.OrbitFieldForm
import PhaseTwo.OrbitFieldCompatible
import PhaseTwo.OrbitRows
import PhaseTwo.OrbitUpper
import PhaseTwo.OrbitGood
import PhaseTwo.OrbitImage
import PhaseTwo.OrbitPair
import PhaseTwo.RepHalf
import PhaseTwo.RepSimple
import PhaseTwo.RepBruhat
import PhaseTwo.RepTorus
import PhaseTwo.RepRegular
import PhaseTwo.RepHighest
import PhaseTwo.RepMinimum
import PhaseTwo.RepNormalizer
import PhaseTwo.RepDescent
import PhaseTwo.RepFace
import PhaseTwo.RepSubtorus
import PhaseTwo.RepMembership
import PhaseTwo.RepRadical
import PhaseTwo.RepLevi
import PhaseTwo.RepLifts
import PhaseTwo.RepOpen
import PhaseTwo.RepSigns
import PhaseTwo.RepDifferences
import PhaseTwo.RepOrder
import PhaseTwo.RepRoots
import PhaseTwo.RepPosition
import PhaseTwo.RepGroup
import PhaseTwo.RepLie
import PhaseTwo.RepDensity
import PhaseTwo.RepCoefficient
import PhaseTwo.RepPairing
import PhaseTwo.RepDetected
import PhaseTwo.OrbitOrder
import PhaseTwo.OrbitQuotient
import PhaseTwo.OrbitGraded
import PhaseTwo.OrbitSymbols
import PhaseTwo.OrbitTangent
import PhaseTwo.OrbitMaps
import PhaseTwo.OrbitLift
import PhaseTwo.OrbitFace
import PhaseTwo.OrbitFieldRegular
import PhaseTwo.SquarePair
import PhaseTwo.SquarePairTest
import PhaseTwo.SquarePairRoots
import PhaseTwo.SquarePairPerfect
import PhaseTwo.SquarePairField
import PhaseTwo.ACArcs
import PhaseTwo.ACPull
import PhaseTwo.SquarePairClosed
import PhaseTwo.SquarePairBase
import PhaseTwo.OrbitFieldClosures
import PhaseTwo.OrbitFieldResult
import PhaseTwo.SquarePairAction
import PhaseTwo.OrbitFieldPair
import PhaseTwo.OrbitFieldSplitData
import PhaseTwo.OrbitFieldSplitRational
import PhaseTwo.ConeScale
import PhaseTwo.ConeScaleBase
import PhaseTwo.OrbitFieldRational
import PhaseTwo.OrbitFieldFace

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
#check @PhaseTwo.FieldTest.ext
#print axioms PhaseTwo.FieldTest.ext
#check @PhaseTwo.FieldTest.lift
#print axioms PhaseTwo.FieldTest.lift
#check @PhaseTwo.FieldTest.lift_apply
#print axioms PhaseTwo.FieldTest.lift_apply
#check @PhaseTwo.FieldTest.points
#print axioms PhaseTwo.FieldTest.points
#check @PhaseTwo.FieldTest.point_injective
#print axioms PhaseTwo.FieldTest.point_injective
#check @PhaseTwo.FieldTest.map
#print axioms PhaseTwo.FieldTest.map
#check @PhaseTwo.FieldTest.map_apply
#print axioms PhaseTwo.FieldTest.map_apply
#check @PhaseTwo.FieldTest.map_injective
#print axioms PhaseTwo.FieldTest.map_injective
#check @PhaseTwo.FieldTest.point_map
#print axioms PhaseTwo.FieldTest.point_map
#check @PhaseTwo.FieldTest.away
#print axioms PhaseTwo.FieldTest.away
#check @PhaseTwo.FieldTest.away_apply
#print axioms PhaseTwo.FieldTest.away_apply
#check @PhaseTwo.FieldTest.away_extends
#print axioms PhaseTwo.FieldTest.away_extends
#check @PhaseTwo.FieldTest.point_away
#print axioms PhaseTwo.FieldTest.point_away
#check @PhaseTwo.FieldTest.Compatible
#print axioms PhaseTwo.FieldTest.Compatible
#check @PhaseTwo.FieldTest.dominant
#print axioms PhaseTwo.FieldTest.dominant
#check @PhaseTwo.KernelField.constant
#print axioms PhaseTwo.KernelField.constant
#check @PhaseTwo.KernelField.orbit_point
#print axioms PhaseTwo.KernelField.orbit_point
#check @PhaseTwo.KernelField.orbit_apply
#print axioms PhaseTwo.KernelField.orbit_apply
#check @PhaseTwo.KernelField.orbit_map
#print axioms PhaseTwo.KernelField.orbit_map
#check @PhaseTwo.KernelField.orbit_injective
#print axioms PhaseTwo.KernelField.orbit_injective
#check @PhaseTwo.KernelField.stabilizer_point
#print axioms PhaseTwo.KernelField.stabilizer_point
#check @PhaseTwo.OrbitField.kernel_map
#print axioms PhaseTwo.OrbitField.kernel_map
#check @PhaseTwo.OrbitField.ideal_map
#print axioms PhaseTwo.OrbitField.ideal_map
#check @PhaseTwo.OrbitField.ideal_base
#print axioms PhaseTwo.OrbitField.ideal_base
#check @PhaseTwo.Orbit.Model
#print axioms PhaseTwo.Orbit.Model
#check @PhaseTwo.Orbit.compare_pull
#print axioms PhaseTwo.Orbit.compare_pull
#check @PhaseTwo.Orbit.Model.stabilizer
#print axioms PhaseTwo.Orbit.Model.stabilizer
#check @PhaseTwo.Orbit.Model.ker
#print axioms PhaseTwo.Orbit.Model.ker
#check @PhaseTwo.Orbit.ideal
#print axioms PhaseTwo.Orbit.ideal
#check @PhaseTwo.Orbit.Closed
#print axioms PhaseTwo.Orbit.Closed
#check @PhaseTwo.Orbit.res
#print axioms PhaseTwo.Orbit.res
#check @PhaseTwo.Orbit.res_zero
#print axioms PhaseTwo.Orbit.res_zero
#check @PhaseTwo.Orbit.res_surj
#print axioms PhaseTwo.Orbit.res_surj
#check @PhaseTwo.Orbit.point
#print axioms PhaseTwo.Orbit.point
#check @PhaseTwo.Orbit.point_res
#print axioms PhaseTwo.Orbit.point_res
#check @PhaseTwo.Orbit.action_exists
#print axioms PhaseTwo.Orbit.action_exists
#check @PhaseTwo.Orbit.action
#print axioms PhaseTwo.Orbit.action
#check @PhaseTwo.Orbit.model
#print axioms PhaseTwo.Orbit.model
#check @PhaseTwo.Orbit.cone_model
#print axioms PhaseTwo.Orbit.cone_model
#check @PhaseTwo.OrbitField.orbit_equivariant
#print axioms PhaseTwo.OrbitField.orbit_equivariant
#check @PhaseTwo.OrbitField.action_exists
#print axioms PhaseTwo.OrbitField.action_exists
#check @PhaseTwo.OrbitField.action
#print axioms PhaseTwo.OrbitField.action
#check @PhaseTwo.OrbitField.equivariant
#print axioms PhaseTwo.OrbitField.equivariant
#check @PhaseTwo.OrbitField.compare
#print axioms PhaseTwo.OrbitField.compare
#check @PhaseTwo.OrbitField.model
#print axioms PhaseTwo.OrbitField.model
#check @PhaseTwo.OrbitField.action_unique
#print axioms PhaseTwo.OrbitField.action_unique
#check @PhaseTwo.OrbitField.domain
#print axioms PhaseTwo.OrbitField.domain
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
#check @PhaseTwo.OrbitField.Presentation
#print axioms PhaseTwo.OrbitField.Presentation
#check @PhaseTwo.OrbitField.Presentation.base
#print axioms PhaseTwo.OrbitField.Presentation.base
#check @PhaseTwo.OrbitField.Presentation.restriction
#print axioms PhaseTwo.OrbitField.Presentation.restriction
#check @PhaseTwo.OrbitField.Presentation.base_res
#print axioms PhaseTwo.OrbitField.Presentation.base_res
#check @PhaseTwo.OrbitField.Presentation.scalar_quotient
#print axioms PhaseTwo.OrbitField.Presentation.scalar_quotient
#check @PhaseTwo.OrbitField.Presentation.exists_action
#print axioms PhaseTwo.OrbitField.Presentation.exists_action
#check @PhaseTwo.OrbitField.Presentation.action
#print axioms PhaseTwo.OrbitField.Presentation.action
#check @PhaseTwo.OrbitField.Presentation.equivariant
#print axioms PhaseTwo.OrbitField.Presentation.equivariant
#check @PhaseTwo.OrbitField.Presentation.point
#print axioms PhaseTwo.OrbitField.Presentation.point
#check @PhaseTwo.OrbitField.Presentation.invariant_extends
#print axioms PhaseTwo.OrbitField.Presentation.invariant_extends
#check @PhaseTwo.OrbitField.Presentation.action_unique
#print axioms PhaseTwo.OrbitField.Presentation.action_unique
#check @PhaseTwo.OrbitField.map_kernel
#print axioms PhaseTwo.OrbitField.map_kernel
#check @PhaseTwo.OrbitField.from_model
#print axioms PhaseTwo.OrbitField.from_model
#check @PhaseTwo.OrbitField.from_rational
#print axioms PhaseTwo.OrbitField.from_rational
#check @PhaseTwo.Orbit.Rows
#print axioms PhaseTwo.Orbit.Rows
#check @PhaseTwo.Orbit.projected_term
#print axioms PhaseTwo.Orbit.projected_term
#check @PhaseTwo.Orbit.rows_of_projection
#print axioms PhaseTwo.Orbit.rows_of_projection
#check @PhaseTwo.Orbit.rows
#print axioms PhaseTwo.Orbit.rows
#check @PhaseTwo.Orbit.Upper
#print axioms PhaseTwo.Orbit.Upper
#check @PhaseTwo.Orbit.upperMap
#print axioms PhaseTwo.Orbit.upperMap
#check @PhaseTwo.Orbit.upperMap_single
#print axioms PhaseTwo.Orbit.upperMap_single
#check @PhaseTwo.Orbit.upperMap_projection
#print axioms PhaseTwo.Orbit.upperMap_projection
#check @PhaseTwo.Orbit.upperMap_detect
#print axioms PhaseTwo.Orbit.upperMap_detect
#check @PhaseTwo.Orbit.upperMap_inj
#print axioms PhaseTwo.Orbit.upperMap_inj
#check @PhaseTwo.Orbit.upperMap_weight
#print axioms PhaseTwo.Orbit.upperMap_weight
#check @PhaseTwo.Orbit.upperMap_surj
#print axioms PhaseTwo.Orbit.upperMap_surj
#check @PhaseTwo.Orbit.upper
#print axioms PhaseTwo.Orbit.upper
#check @PhaseTwo.Orbit.Rows.slot
#print axioms PhaseTwo.Orbit.Rows.slot
#check @PhaseTwo.Orbit.Rows.slot_apply
#print axioms PhaseTwo.Orbit.Rows.slot_apply
#check @PhaseTwo.Orbit.Rows.stage
#print axioms PhaseTwo.Orbit.Rows.stage
#check @PhaseTwo.Orbit.Rows.stable
#print axioms PhaseTwo.Orbit.Rows.stable
#check @PhaseTwo.Orbit.Rows.empty
#print axioms PhaseTwo.Orbit.Rows.empty
#check @PhaseTwo.Orbit.Rows.full
#print axioms PhaseTwo.Orbit.Rows.full
#check @PhaseTwo.Orbit.Rows.entry
#print axioms PhaseTwo.Orbit.Rows.entry
#check @PhaseTwo.Orbit.Rows.entry_surj
#print axioms PhaseTwo.Orbit.Rows.entry_surj
#check @PhaseTwo.Orbit.Rows.step
#print axioms PhaseTwo.Orbit.Rows.step
#check @PhaseTwo.Orbit.Rows.rowChain
#print axioms PhaseTwo.Orbit.Rows.rowChain
#check @PhaseTwo.Orbit.Rows.good
#print axioms PhaseTwo.Orbit.Rows.good
#check @PhaseTwo.Orbit.Full
#print axioms PhaseTwo.Orbit.Full
#check @PhaseTwo.Orbit.translate_pull
#print axioms PhaseTwo.Orbit.translate_pull
#check @PhaseTwo.Orbit.translate_conj
#print axioms PhaseTwo.Orbit.translate_conj
#check @PhaseTwo.Orbit.Full.of_translate
#print axioms PhaseTwo.Orbit.Full.of_translate
#check @PhaseTwo.Orbit.Chain
#print axioms PhaseTwo.Orbit.Chain
#check @PhaseTwo.Orbit.Model.bounds
#print axioms PhaseTwo.Orbit.Model.bounds
#check @PhaseTwo.Orbit.Model.chain
#print axioms PhaseTwo.Orbit.Model.chain
#check @PhaseTwo.Orbit.Model.lifts
#print axioms PhaseTwo.Orbit.Model.lifts
#check @PhaseTwo.Orbit.Model.lie_restriction
#print axioms PhaseTwo.Orbit.Model.lie_restriction
#check @PhaseTwo.Orbit.Model.full_of_row
#print axioms PhaseTwo.Orbit.Model.full_of_row
#check @PhaseTwo.Orbit.atE
#print axioms PhaseTwo.Orbit.atE
#check @PhaseTwo.Orbit.groupPull
#print axioms PhaseTwo.Orbit.groupPull
#check @PhaseTwo.Orbit.groupPull_apply
#print axioms PhaseTwo.Orbit.groupPull_apply
#check @PhaseTwo.Orbit.pull_pair
#print axioms PhaseTwo.Orbit.pull_pair
#check @PhaseTwo.Orbit.stabilizer_pair
#print axioms PhaseTwo.Orbit.stabilizer_pair
#check @PhaseTwo.Orbit.group_full
#print axioms PhaseTwo.Orbit.group_full
#check @PhaseTwo.Orbit.cone_full_of_covered
#print axioms PhaseTwo.Orbit.cone_full_of_covered
#check @PhaseTwo.Orbit.cone_full_of_move
#print axioms PhaseTwo.Orbit.cone_full_of_move
#check @PhaseTwo.Orbit.groupIdeal
#print axioms PhaseTwo.Orbit.groupIdeal
#check @PhaseTwo.Orbit.GroupCoord
#print axioms PhaseTwo.Orbit.GroupCoord
#check @PhaseTwo.Orbit.groupRes
#print axioms PhaseTwo.Orbit.groupRes
#check @PhaseTwo.Orbit.groupAction
#print axioms PhaseTwo.Orbit.groupAction
#check @PhaseTwo.Orbit.groupPoint
#print axioms PhaseTwo.Orbit.groupPoint
#check @PhaseTwo.Orbit.group_model
#print axioms PhaseTwo.Orbit.group_model
#check @PhaseTwo.Orbit.groupIdeal_prime
#print axioms PhaseTwo.Orbit.groupIdeal_prime
#check @PhaseTwo.Orbit.groupRes_zero
#print axioms PhaseTwo.Orbit.groupRes_zero
#check @PhaseTwo.Orbit.stabilizer_close
#print axioms PhaseTwo.Orbit.stabilizer_close
#check @PhaseTwo.Rep.half_weight_pos
#print axioms PhaseTwo.Rep.half_weight_pos
#check @PhaseTwo.Rep.half_le_plus
#print axioms PhaseTwo.Rep.half_le_plus
#check @PhaseTwo.Rep.wall
#print axioms PhaseTwo.Rep.wall
#check @PhaseTwo.Rep.wall_zero
#print axioms PhaseTwo.Rep.wall_zero
#check @PhaseTwo.Rep.wall_pos
#print axioms PhaseTwo.Rep.wall_pos
#check @PhaseTwo.Rep.wall_half
#print axioms PhaseTwo.Rep.wall_half
#check @PhaseTwo.Rep.reverse_rising
#print axioms PhaseTwo.Rep.reverse_rising
#check @PhaseTwo.Rep.parameter_fixed
#print axioms PhaseTwo.Rep.parameter_fixed
#check @PhaseTwo.Rep.reflection_fixed
#print axioms PhaseTwo.Rep.reflection_fixed
#check @PhaseTwo.Rep.wall_factor
#print axioms PhaseTwo.Rep.wall_factor
#check @PhaseTwo.Rep.simple_right
#print axioms PhaseTwo.Rep.simple_right
#check @PhaseTwo.Rep.reflEquiv
#print axioms PhaseTwo.Rep.reflEquiv
#check @PhaseTwo.Rep.Cell
#print axioms PhaseTwo.Rep.Cell
#check @PhaseTwo.Rep.cell_one
#print axioms PhaseTwo.Rep.cell_one
#check @PhaseTwo.Rep.Cell.right
#print axioms PhaseTwo.Rep.Cell.right
#check @PhaseTwo.Rep.moved_root
#print axioms PhaseTwo.Rep.moved_root
#check @PhaseTwo.Rep.moved_positive
#print axioms PhaseTwo.Rep.moved_positive
#check @PhaseTwo.Rep.gauss_cross
#print axioms PhaseTwo.Rep.gauss_cross
#check @PhaseTwo.Rep.cell_simple
#print axioms PhaseTwo.Rep.cell_simple
#check @PhaseTwo.Rep.cellStabilizer
#print axioms PhaseTwo.Rep.cellStabilizer
#check @PhaseTwo.Rep.plus_stabilizes
#print axioms PhaseTwo.Rep.plus_stabilizes
#check @PhaseTwo.Rep.bruhat
#print axioms PhaseTwo.Rep.bruhat
#check @PhaseTwo.Rep.opposite_constant
#print axioms PhaseTwo.Rep.opposite_constant
#check @PhaseTwo.Rep.fixed_cell
#print axioms PhaseTwo.Rep.fixed_cell
#check @PhaseTwo.Rep.fixed_regular
#print axioms PhaseTwo.Rep.fixed_regular
#check @PhaseTwo.Rep.regular_line
#print axioms PhaseTwo.Rep.regular_line
#check @PhaseTwo.Rep.torus_of_id
#print axioms PhaseTwo.Rep.torus_of_id
#check @PhaseTwo.Rep.normalizer_compare
#print axioms PhaseTwo.Rep.normalizer_compare
#check @PhaseTwo.Rep.signed_pair
#print axioms PhaseTwo.Rep.signed_pair
#check @PhaseTwo.Rep.negative_pair
#print axioms PhaseTwo.Rep.negative_pair
#check @PhaseTwo.Rep.sum_regular
#print axioms PhaseTwo.Rep.sum_regular
#check @PhaseTwo.Rep.preserves_pos_id
#print axioms PhaseTwo.Rep.preserves_pos_id
#check @PhaseTwo.Rep.sum_stabilizer
#print axioms PhaseTwo.Rep.sum_stabilizer
#check @PhaseTwo.Rep.sum_injective
#print axioms PhaseTwo.Rep.sum_injective
#check @PhaseTwo.Rep.LowestAt
#print axioms PhaseTwo.Rep.LowestAt
#check @PhaseTwo.Rep.LowestAt.unique
#print axioms PhaseTwo.Rep.LowestAt.unique
#check @PhaseTwo.Rep.LowestAt.pure
#print axioms PhaseTwo.Rep.LowestAt.pure
#check @PhaseTwo.Rep.act_ne
#print axioms PhaseTwo.Rep.act_ne
#check @PhaseTwo.Rep.exists_highest
#print axioms PhaseTwo.Rep.exists_highest
#check @PhaseTwo.Rep.highest_plus
#print axioms PhaseTwo.Rep.highest_plus
#check @PhaseTwo.Rep.plus_lowest
#print axioms PhaseTwo.Rep.plus_lowest
#check @PhaseTwo.Rep.minus_bound
#print axioms PhaseTwo.Rep.minus_bound
#check @PhaseTwo.Rep.cell_lowest
#print axioms PhaseTwo.Rep.cell_lowest
#check @PhaseTwo.Rep.highest_detects_plus
#print axioms PhaseTwo.Rep.highest_detects_plus
#check @PhaseTwo.Rep.minimum_realized
#print axioms PhaseTwo.Rep.minimum_realized
#check @PhaseTwo.Rep.conjugate_inv
#print axioms PhaseTwo.Rep.conjugate_inv
#check @PhaseTwo.Rep.shift_cell
#print axioms PhaseTwo.Rep.shift_cell
#check @PhaseTwo.Rep.minimum_cell
#print axioms PhaseTwo.Rep.minimum_cell
#check @PhaseTwo.Rep.inverse_action
#print axioms PhaseTwo.Rep.inverse_action
#check @PhaseTwo.Rep.opposite_minimal
#print axioms PhaseTwo.Rep.opposite_minimal
#check @PhaseTwo.Rep.implements_mul_torus
#print axioms PhaseTwo.Rep.implements_mul_torus
#check @PhaseTwo.Rep.MinimalHeight
#print axioms PhaseTwo.Rep.MinimalHeight
#check @PhaseTwo.Rep.minimal_factor_torus
#print axioms PhaseTwo.Rep.minimal_factor_torus
#check @PhaseTwo.Rep.minimal_normalizer
#print axioms PhaseTwo.Rep.minimal_normalizer
#check @PhaseTwo.Rep.conjugate_normalizer
#print axioms PhaseTwo.Rep.conjugate_normalizer
#check @PhaseTwo.Rep.refl_apply
#print axioms PhaseTwo.Rep.refl_apply
#check @PhaseTwo.Rep.right_increases
#print axioms PhaseTwo.Rep.right_increases
#check @PhaseTwo.Rep.left_increases
#print axioms PhaseTwo.Rep.left_increases
#check @PhaseTwo.Rep.action_involutive
#print axioms PhaseTwo.Rep.action_involutive
#check @PhaseTwo.Rep.conjugation_increases
#print axioms PhaseTwo.Rep.conjugation_increases
#check @PhaseTwo.Rep.maximal_normalizer
#print axioms PhaseTwo.Rep.maximal_normalizer
#check @PhaseTwo.Rep.root_induction
#print axioms PhaseTwo.Rep.root_induction
#check @PhaseTwo.Rep.DominantCochar
#print axioms PhaseTwo.Rep.DominantCochar
#check @PhaseTwo.Rep.Preserves
#print axioms PhaseTwo.Rep.Preserves
#check @PhaseTwo.Rep.OppositeOn
#print axioms PhaseTwo.Rep.OppositeOn
#check @PhaseTwo.Rep.face
#print axioms PhaseTwo.Rep.face
#check @PhaseTwo.Rep.face_apply
#print axioms PhaseTwo.Rep.face_apply
#check @PhaseTwo.Rep.face_fixed
#print axioms PhaseTwo.Rep.face_fixed
#check @PhaseTwo.Rep.face_roots
#print axioms PhaseTwo.Rep.face_roots
#check @PhaseTwo.Rep.standard_position
#print axioms PhaseTwo.Rep.standard_position
#check @PhaseTwo.Rep.pairing_quotient
#print axioms PhaseTwo.Rep.pairing_quotient
#check @PhaseTwo.Rep.subtorus
#print axioms PhaseTwo.Rep.subtorus
#check @PhaseTwo.Rep.subtorus_at
#print axioms PhaseTwo.Rep.subtorus_at
#check @PhaseTwo.Rep.torus_subcentral
#print axioms PhaseTwo.Rep.torus_subcentral
#check @PhaseTwo.Rep.line_subcentral
#print axioms PhaseTwo.Rep.line_subcentral
#check @PhaseTwo.Rep.reflection_subcentral
#print axioms PhaseTwo.Rep.reflection_subcentral
#check @PhaseTwo.Rep.central_ad
#print axioms PhaseTwo.Rep.central_ad
#check @PhaseTwo.Rep.subcentral_weight
#print axioms PhaseTwo.Rep.subcentral_weight
#check @PhaseTwo.Rep.positives_of_simple
#print axioms PhaseTwo.Rep.positives_of_simple
#check @PhaseTwo.Rep.descent_perpendicular
#print axioms PhaseTwo.Rep.descent_perpendicular
#check @PhaseTwo.Rep.reflection_preserves
#print axioms PhaseTwo.Rep.reflection_preserves
#check @PhaseTwo.Rep.normalizer_in
#print axioms PhaseTwo.Rep.normalizer_in
#check @PhaseTwo.Rep.normalizer_subcentral
#print axioms PhaseTwo.Rep.normalizer_subcentral
#check @PhaseTwo.Rep.unipotent_product
#print axioms PhaseTwo.Rep.unipotent_product
#check @PhaseTwo.Rep.normalized_ad
#print axioms PhaseTwo.Rep.normalized_ad
#check @PhaseTwo.Rep.reflection_normalizes_product
#print axioms PhaseTwo.Rep.reflection_normalizes_product
#check @PhaseTwo.Rep.radical_parameter
#print axioms PhaseTwo.Rep.radical_parameter
#check @PhaseTwo.Rep.radical_impossible
#print axioms PhaseTwo.Rep.radical_impossible
#check @PhaseTwo.Rep.central_no_radical
#print axioms PhaseTwo.Rep.central_no_radical
#check @PhaseTwo.Rep.central_closed
#print axioms PhaseTwo.Rep.central_closed
#check @PhaseTwo.Rep.central_isLevi
#print axioms PhaseTwo.Rep.central_isLevi
#check @PhaseTwo.Rep.image_normal
#print axioms PhaseTwo.Rep.image_normal
#check @PhaseTwo.Rep.image_unipotent
#print axioms PhaseTwo.Rep.image_unipotent
#check @PhaseTwo.Rep.central_reductive
#print axioms PhaseTwo.Rep.central_reductive
#check @PhaseTwo.Rep.inherited_maximal
#print axioms PhaseTwo.Rep.inherited_maximal
#check @PhaseTwo.Rep.torus_square_injective
#print axioms PhaseTwo.Rep.torus_square_injective
#check @PhaseTwo.Rep.conjugate_lifts_by_torus
#print axioms PhaseTwo.Rep.conjugate_lifts_by_torus
#check @PhaseTwo.Rep.conjugate_lifts
#print axioms PhaseTwo.Rep.conjugate_lifts
#check @PhaseTwo.Rep.cascade_implements
#print axioms PhaseTwo.Rep.cascade_implements
#check @PhaseTwo.Rep.conjugate_cascade
#print axioms PhaseTwo.Rep.conjugate_cascade
#check @PhaseTwo.Rep.OpenAt
#print axioms PhaseTwo.Rep.OpenAt
#check @PhaseTwo.Rep.same_cell_orbit
#print axioms PhaseTwo.Rep.same_cell_orbit
#check @PhaseTwo.Rep.open_at_minimum
#print axioms PhaseTwo.Rep.open_at_minimum
#check @PhaseTwo.Rep.exists_open_normalizer
#print axioms PhaseTwo.Rep.exists_open_normalizer
#check @PhaseTwo.Rep.moved_negative
#print axioms PhaseTwo.Rep.moved_negative
#check @PhaseTwo.Rep.fixed_parameter_weight
#print axioms PhaseTwo.Rep.fixed_parameter_weight
#check @PhaseTwo.Rep.minimal_commutes
#print axioms PhaseTwo.Rep.minimal_commutes
#check @PhaseTwo.Rep.minimal_signs
#print axioms PhaseTwo.Rep.minimal_signs
#check @PhaseTwo.Rep.fixed_pair
#print axioms PhaseTwo.Rep.fixed_pair
#check @PhaseTwo.Rep.moved_pair
#print axioms PhaseTwo.Rep.moved_pair
#check @PhaseTwo.Rep.dominant_differences
#print axioms PhaseTwo.Rep.dominant_differences
#check @PhaseTwo.Rep.refine_order
#print axioms PhaseTwo.Rep.refine_order
#check @PhaseTwo.Rep.ordered_line
#print axioms PhaseTwo.Rep.ordered_line
#check @PhaseTwo.Rep.inherited_chamber
#print axioms PhaseTwo.Rep.inherited_chamber
#check @PhaseTwo.Rep.inherited_regular
#print axioms PhaseTwo.Rep.inherited_regular
#check @PhaseTwo.Rep.subcentral_weights
#print axioms PhaseTwo.Rep.subcentral_weights
#check @PhaseTwo.Rep.negated_iff
#print axioms PhaseTwo.Rep.negated_iff
#check @PhaseTwo.Rep.inherited_implementation
#print axioms PhaseTwo.Rep.inherited_implementation
#check @PhaseTwo.Rep.RootPosition
#print axioms PhaseTwo.Rep.RootPosition
#check @PhaseTwo.Rep.standard_signs
#print axioms PhaseTwo.Rep.standard_signs
#check @PhaseTwo.Rep.central_position
#print axioms PhaseTwo.Rep.central_position
#check @PhaseTwo.Rep.RootPosition.implements
#print axioms PhaseTwo.Rep.RootPosition.implements
#check @PhaseTwo.Rep.group_representative_at
#print axioms PhaseTwo.Rep.group_representative_at
#check @PhaseTwo.Rep.group_representative
#print axioms PhaseTwo.Rep.group_representative
#check @PhaseTwo.Rep.exp_cascade_conjugate
#print axioms PhaseTwo.Rep.exp_cascade_conjugate
#check @PhaseTwo.Rep.lieImage
#print axioms PhaseTwo.Rep.lieImage
#check @PhaseTwo.Rep.lie_from_group
#print axioms PhaseTwo.Rep.lie_from_group
#check @PhaseTwo.Rep.lie_representative_at
#print axioms PhaseTwo.Rep.lie_representative_at
#check @PhaseTwo.Rep.lie_representative
#print axioms PhaseTwo.Rep.lie_representative
#check @PhaseTwo.Rep.scalable
#print axioms PhaseTwo.Rep.scalable
#check @PhaseTwo.Rep.conjugation_eval
#print axioms PhaseTwo.Rep.conjugation_eval
#check @PhaseTwo.Rep.dense_of_open
#print axioms PhaseTwo.Rep.dense_of_open
#check @PhaseTwo.Rep.group_borel_dense
#print axioms PhaseTwo.Rep.group_borel_dense
#check @PhaseTwo.Rep.tr_pair
#print axioms PhaseTwo.Rep.tr_pair
#check @PhaseTwo.Rep.borel_dense
#print axioms PhaseTwo.Rep.borel_dense
#check @PhaseTwo.Rep.highest_normalizer_weight
#print axioms PhaseTwo.Rep.highest_normalizer_weight
#check @PhaseTwo.Rep.dominant_reversed
#print axioms PhaseTwo.Rep.dominant_reversed
#check @PhaseTwo.Rep.fixed_coefficient
#print axioms PhaseTwo.Rep.fixed_coefficient
#check @PhaseTwo.Rep.fixed_to_cup
#print axioms PhaseTwo.Rep.fixed_to_cup
#check @PhaseTwo.Rep.fixed_to_cup_eval
#print axioms PhaseTwo.Rep.fixed_to_cup_eval
#check @PhaseTwo.Rep.cup_point_ext
#print axioms PhaseTwo.Rep.cup_point_ext
#check @PhaseTwo.Rep.fixed_to_cup_act
#print axioms PhaseTwo.Rep.fixed_to_cup_act
#check @PhaseTwo.Rep.detected_line
#print axioms PhaseTwo.Rep.detected_line
#check @PhaseTwo.Rep.torus_detected
#print axioms PhaseTwo.Rep.torus_detected
#check @PhaseTwo.Rep.exists_open_pair
#print axioms PhaseTwo.Rep.exists_open_pair
#check @PhaseTwo.Rep.exists_detected
#print axioms PhaseTwo.Rep.exists_detected
#check @PhaseTwo.Rep.exists_covered
#print axioms PhaseTwo.Rep.exists_covered
#check @PhaseTwo.Orbit.cone_full
#print axioms PhaseTwo.Orbit.cone_full
#check @PhaseTwo.Orbit.restriction_and_images
#print axioms PhaseTwo.Orbit.restriction_and_images
#check @PhaseTwo.Orbit.coneIdeal
#print axioms PhaseTwo.Orbit.coneIdeal
#check @PhaseTwo.Orbit.coneIdeal_mem
#print axioms PhaseTwo.Orbit.coneIdeal_mem
#check @PhaseTwo.Orbit.coneIdeal_prime
#print axioms PhaseTwo.Orbit.coneIdeal_prime
#check @PhaseTwo.Orbit.eval_pair_mem
#print axioms PhaseTwo.Orbit.eval_pair_mem
#check @PhaseTwo.Orbit.psiIdeal_eq
#print axioms PhaseTwo.Orbit.psiIdeal_eq
#check @PhaseTwo.Orbit.pair_locus
#print axioms PhaseTwo.Orbit.pair_locus
#check @PhaseTwo.Orbit.inclusion_iff
#print axioms PhaseTwo.Orbit.inclusion_iff
#check @PhaseTwo.Orbit.groupClosures
#print axioms PhaseTwo.Orbit.groupClosures
#check @PhaseTwo.Orbit.group_mem
#print axioms PhaseTwo.Orbit.group_mem
#check @PhaseTwo.Orbit.order
#print axioms PhaseTwo.Orbit.order
#check @PhaseTwo.Orbit.order_apply
#print axioms PhaseTwo.Orbit.order_apply
#check @PhaseTwo.Orbit.stable
#print axioms PhaseTwo.Orbit.stable
#check @PhaseTwo.Orbit.equiv_quotients
#print axioms PhaseTwo.Orbit.equiv_quotients
#check @PhaseTwo.Orbit.equivariant_quotients
#print axioms PhaseTwo.Orbit.equivariant_quotients
#check @PhaseTwo.Orbit.lift_quotients
#print axioms PhaseTwo.Orbit.lift_quotients
#check @PhaseTwo.Orbit.survive_quotients
#print axioms PhaseTwo.Orbit.survive_quotients
#check @PhaseTwo.Orbit.changeGr
#print axioms PhaseTwo.Orbit.changeGr
#check @PhaseTwo.Orbit.changeGr_term
#print axioms PhaseTwo.Orbit.changeGr_term
#check @PhaseTwo.Orbit.gradedQuot
#print axioms PhaseTwo.Orbit.gradedQuot
#check @PhaseTwo.Orbit.gradedQuot_term
#print axioms PhaseTwo.Orbit.gradedQuot_term
#check @PhaseTwo.Orbit.gradedQuot_surj
#print axioms PhaseTwo.Orbit.gradedQuot_surj
#check @PhaseTwo.Orbit.grIncl_squares
#print axioms PhaseTwo.Orbit.grIncl_squares
#check @PhaseTwo.Orbit.LieImage
#print axioms PhaseTwo.Orbit.LieImage
#check @PhaseTwo.Orbit.GroupImage
#print axioms PhaseTwo.Orbit.GroupImage
#check @PhaseTwo.Orbit.tangent
#print axioms PhaseTwo.Orbit.tangent
#check @PhaseTwo.Orbit.atOne
#print axioms PhaseTwo.Orbit.atOne
#check @PhaseTwo.Orbit.tangentQuot
#print axioms PhaseTwo.Orbit.tangentQuot
#check @PhaseTwo.Orbit.tangentQuot_surjective
#print axioms PhaseTwo.Orbit.tangentQuot_surjective
#check @PhaseTwo.Orbit.paired
#print axioms PhaseTwo.Orbit.paired
#check @PhaseTwo.Orbit.onLie
#print axioms PhaseTwo.Orbit.onLie
#check @PhaseTwo.Orbit.paired_onLie
#print axioms PhaseTwo.Orbit.paired_onLie
#check @PhaseTwo.Orbit.onLie_zero
#print axioms PhaseTwo.Orbit.onLie_zero
#check @PhaseTwo.Orbit.grading
#print axioms PhaseTwo.Orbit.grading
#check @PhaseTwo.Orbit.grading_proj
#print axioms PhaseTwo.Orbit.grading_proj
#check @PhaseTwo.Orbit.order_induced
#print axioms PhaseTwo.Orbit.order_induced
#check @PhaseTwo.Orbit.sub_induced
#print axioms PhaseTwo.Orbit.sub_induced
#check @PhaseTwo.Orbit.symbols
#print axioms PhaseTwo.Orbit.symbols
#check @PhaseTwo.Orbit.symbols_term
#print axioms PhaseTwo.Orbit.symbols_term
#check @PhaseTwo.Orbit.embed
#print axioms PhaseTwo.Orbit.embed
#check @PhaseTwo.Orbit.embed_inj
#print axioms PhaseTwo.Orbit.embed_inj
#check @PhaseTwo.Orbit.ambient
#print axioms PhaseTwo.Orbit.ambient
#check @PhaseTwo.Orbit.ambient_eval
#print axioms PhaseTwo.Orbit.ambient_eval
#check @PhaseTwo.Orbit.ambient_square
#print axioms PhaseTwo.Orbit.ambient_square
#check @PhaseTwo.Orbit.ambient_term
#print axioms PhaseTwo.Orbit.ambient_term
#check @PhaseTwo.Orbit.tangentQuot_term
#print axioms PhaseTwo.Orbit.tangentQuot_term
#check @PhaseTwo.Orbit.tangent_commutes
#print axioms PhaseTwo.Orbit.tangent_commutes
#check @PhaseTwo.Orbit.coord_domain
#print axioms PhaseTwo.Orbit.coord_domain
#check @PhaseTwo.Orbit.group_domain
#print axioms PhaseTwo.Orbit.group_domain
#check @PhaseTwo.Orbit.square_symbol_zero
#print axioms PhaseTwo.Orbit.square_symbol_zero
#check @PhaseTwo.Orbit.tangentMap
#print axioms PhaseTwo.Orbit.tangentMap
#check @PhaseTwo.Orbit.tangentMap_quot
#print axioms PhaseTwo.Orbit.tangentMap_quot
#check @PhaseTwo.Orbit.tangentMap_surj
#print axioms PhaseTwo.Orbit.tangentMap_surj
#check @PhaseTwo.Orbit.tangentMap_zero
#print axioms PhaseTwo.Orbit.tangentMap_zero
#check @PhaseTwo.Orbit.tangentMap_ker
#print axioms PhaseTwo.Orbit.tangentMap_ker
#check @PhaseTwo.Orbit.reducedTangent
#print axioms PhaseTwo.Orbit.reducedTangent
#check @PhaseTwo.Orbit.reducedTangent_mk
#print axioms PhaseTwo.Orbit.reducedTangent_mk
#check @PhaseTwo.Orbit.initialMap
#print axioms PhaseTwo.Orbit.initialMap
#check @PhaseTwo.Orbit.initialMap_surj
#print axioms PhaseTwo.Orbit.initialMap_surj
#check @PhaseTwo.Orbit.embedded
#print axioms PhaseTwo.Orbit.embedded
#check @PhaseTwo.Orbit.tangent_order
#print axioms PhaseTwo.Orbit.tangent_order
#check @PhaseTwo.Orbit.lieAct
#print axioms PhaseTwo.Orbit.lieAct
#check @PhaseTwo.Orbit.lieRing
#print axioms PhaseTwo.Orbit.lieRing
#check @PhaseTwo.Orbit.groupRing
#print axioms PhaseTwo.Orbit.groupRing
#check @PhaseTwo.Orbit.cupL
#print axioms PhaseTwo.Orbit.cupL
#check @PhaseTwo.Orbit.cupG
#print axioms PhaseTwo.Orbit.cupG
#check @PhaseTwo.Orbit.cupL_apply
#print axioms PhaseTwo.Orbit.cupL_apply
#check @PhaseTwo.Orbit.cupG_apply
#print axioms PhaseTwo.Orbit.cupG_apply
#check @PhaseTwo.Orbit.cupL_surj
#print axioms PhaseTwo.Orbit.cupL_surj
#check @PhaseTwo.Orbit.cupG_surj
#print axioms PhaseTwo.Orbit.cupG_surj
#check @PhaseTwo.Orbit.cupL_zero
#print axioms PhaseTwo.Orbit.cupL_zero
#check @PhaseTwo.Orbit.cup_ker
#print axioms PhaseTwo.Orbit.cup_ker
#check @PhaseTwo.Orbit.cup_tr
#print axioms PhaseTwo.Orbit.cup_tr
#check @PhaseTwo.Orbit.cupL_equiv
#print axioms PhaseTwo.Orbit.cupL_equiv
#check @PhaseTwo.Orbit.cupG_equiv
#print axioms PhaseTwo.Orbit.cupG_equiv
#check @PhaseTwo.Orbit.paired_invariants
#print axioms PhaseTwo.Orbit.paired_invariants
#check @PhaseTwo.Orbit.lieU
#print axioms PhaseTwo.Orbit.lieU
#check @PhaseTwo.Orbit.groupU
#print axioms PhaseTwo.Orbit.groupU
#check @PhaseTwo.Orbit.lieU_equiv
#print axioms PhaseTwo.Orbit.lieU_equiv
#check @PhaseTwo.Orbit.groupU_equiv
#print axioms PhaseTwo.Orbit.groupU_equiv
#check @PhaseTwo.Orbit.lieU_surj
#print axioms PhaseTwo.Orbit.lieU_surj
#check @PhaseTwo.Orbit.groupU_surj
#print axioms PhaseTwo.Orbit.groupU_surj
#check @PhaseTwo.Orbit.untwist_ker
#print axioms PhaseTwo.Orbit.untwist_ker
#check @PhaseTwo.Orbit.untwist_tr
#print axioms PhaseTwo.Orbit.untwist_tr
#check @PhaseTwo.Orbit.lift_detected
#print axioms PhaseTwo.Orbit.lift_detected
#check @PhaseTwo.Orbit.lift_lie
#print axioms PhaseTwo.Orbit.lift_lie
#check @PhaseTwo.Orbit.lift_group
#print axioms PhaseTwo.Orbit.lift_group
#check @PhaseTwo.Orbit.RegularRing
#print axioms PhaseTwo.Orbit.RegularRing
#check @PhaseTwo.Orbit.FaceConclusion
#print axioms PhaseTwo.Orbit.FaceConclusion
#check @PhaseTwo.Orbit.untwist_regular
#print axioms PhaseTwo.Orbit.untwist_regular
#check @PhaseTwo.Orbit.face_conclusion
#print axioms PhaseTwo.Orbit.face_conclusion
#check @PhaseTwo.Orbit.survives_all
#print axioms PhaseTwo.Orbit.survives_all
#check @PhaseTwo.Orbit.paired_face
#print axioms PhaseTwo.Orbit.paired_face
#check @PhaseTwo.OrbitField.Regular
#print axioms PhaseTwo.OrbitField.Regular
#check @PhaseTwo.OrbitField.Krull
#print axioms PhaseTwo.OrbitField.Krull
#check @PhaseTwo.OrbitField.regular_of_base
#print axioms PhaseTwo.OrbitField.regular_of_base
#check @PhaseTwo.OrbitField.Presentation.first
#print axioms PhaseTwo.OrbitField.Presentation.first
#check @PhaseTwo.OrbitField.Presentation.lie
#print axioms PhaseTwo.OrbitField.Presentation.lie
#check @PhaseTwo.OrbitField.Presentation.regular
#print axioms PhaseTwo.OrbitField.Presentation.regular
#check @PhaseTwo.SquarePair.onCone
#print axioms PhaseTwo.SquarePair.onCone
#check @PhaseTwo.SquarePair.onGroup
#print axioms PhaseTwo.SquarePair.onGroup
#check @PhaseTwo.SquarePair.cone_injective
#print axioms PhaseTwo.SquarePair.cone_injective
#check @PhaseTwo.SquarePair.group_injective
#print axioms PhaseTwo.SquarePair.group_injective
#check @PhaseTwo.SquarePair.cone_squares
#print axioms PhaseTwo.SquarePair.cone_squares
#check @PhaseTwo.SquarePair.group_squares
#print axioms PhaseTwo.SquarePair.group_squares
#check @PhaseTwo.SquarePair.fromCone
#print axioms PhaseTwo.SquarePair.fromCone
#check @PhaseTwo.SquarePair.fromGroup
#print axioms PhaseTwo.SquarePair.fromGroup
#check @PhaseTwo.SquarePair.cone_lift
#print axioms PhaseTwo.SquarePair.cone_lift
#check @PhaseTwo.SquarePair.group_lift
#print axioms PhaseTwo.SquarePair.group_lift
#check @PhaseTwo.SquarePair.lift_cone
#print axioms PhaseTwo.SquarePair.lift_cone
#check @PhaseTwo.SquarePair.lift_group
#print axioms PhaseTwo.SquarePair.lift_group
#check @PhaseTwo.SquarePair.forward
#print axioms PhaseTwo.SquarePair.forward
#check @PhaseTwo.SquarePair.backward
#print axioms PhaseTwo.SquarePair.backward
#check @PhaseTwo.SquarePair.forward_apply
#print axioms PhaseTwo.SquarePair.forward_apply
#check @PhaseTwo.SquarePair.backward_apply
#print axioms PhaseTwo.SquarePair.backward_apply
#check @PhaseTwo.SquarePair.forward_group
#print axioms PhaseTwo.SquarePair.forward_group
#check @PhaseTwo.SquarePair.backward_cone
#print axioms PhaseTwo.SquarePair.backward_cone
#check @PhaseTwo.SquarePair.forward_backward
#print axioms PhaseTwo.SquarePair.forward_backward
#check @PhaseTwo.SquarePair.backward_forward
#print axioms PhaseTwo.SquarePair.backward_forward
#check @PhaseTwo.SquarePair.forward_scalar
#print axioms PhaseTwo.SquarePair.forward_scalar
#check @PhaseTwo.SquarePair.backward_scalar
#print axioms PhaseTwo.SquarePair.backward_scalar
#check @PhaseTwo.SquarePair.Paired
#print axioms PhaseTwo.SquarePair.Paired
#check @PhaseTwo.SquarePair.Paired.map
#print axioms PhaseTwo.SquarePair.Paired.map
#check @PhaseTwo.SquarePair.Paired.forward_eq
#print axioms PhaseTwo.SquarePair.Paired.forward_eq
#check @PhaseTwo.SquarePair.Paired.backward_eq
#print axioms PhaseTwo.SquarePair.Paired.backward_eq
#check @PhaseTwo.SquarePair.sq_injective
#print axioms PhaseTwo.SquarePair.sq_injective
#check @PhaseTwo.SquarePair.paired_iff_forward
#print axioms PhaseTwo.SquarePair.paired_iff_forward
#check @PhaseTwo.SquarePair.paired_iff_backward
#print axioms PhaseTwo.SquarePair.paired_iff_backward
#check @PhaseTwo.SquarePair.Paired.right
#print axioms PhaseTwo.SquarePair.Paired.right
#check @PhaseTwo.SquarePair.Paired.left
#print axioms PhaseTwo.SquarePair.Paired.left
#check @PhaseTwo.SquarePair.root_hom
#print axioms PhaseTwo.SquarePair.root_hom
#check @PhaseTwo.SquarePair.group_exists
#print axioms PhaseTwo.SquarePair.group_exists
#check @PhaseTwo.SquarePair.cone_exists
#print axioms PhaseTwo.SquarePair.cone_exists
#check @PhaseTwo.SquarePair.group_perfect
#print axioms PhaseTwo.SquarePair.group_perfect
#check @PhaseTwo.SquarePair.cone_perfect
#print axioms PhaseTwo.SquarePair.cone_perfect
#check @PhaseTwo.SquarePair.points
#print axioms PhaseTwo.SquarePair.points
#check @PhaseTwo.SquarePair.paired
#print axioms PhaseTwo.SquarePair.paired
#check @PhaseTwo.SquarePair.paired_symm
#print axioms PhaseTwo.SquarePair.paired_symm
#check @PhaseTwo.SquarePair.points_iff
#print axioms PhaseTwo.SquarePair.points_iff
#check @PhaseTwo.SquarePair.natural
#print axioms PhaseTwo.SquarePair.natural
#check @PhaseTwo.SquarePair.natural_symm
#print axioms PhaseTwo.SquarePair.natural_symm
#check @PhaseTwo.SquarePair.cone_field
#print axioms PhaseTwo.SquarePair.cone_field
#check @PhaseTwo.SquarePair.group_field
#print axioms PhaseTwo.SquarePair.group_field
#check @PhaseTwo.SquarePair.fromCone_field
#print axioms PhaseTwo.SquarePair.fromCone_field
#check @PhaseTwo.SquarePair.fromGroup_field
#print axioms PhaseTwo.SquarePair.fromGroup_field
#check @PhaseTwo.SquarePair.forward_field
#print axioms PhaseTwo.SquarePair.forward_field
#check @PhaseTwo.SquarePair.backward_field
#print axioms PhaseTwo.SquarePair.backward_field
#check @CharTwo.PhaseTwo.AC.path
#print axioms CharTwo.PhaseTwo.AC.path
#check @CharTwo.PhaseTwo.AC.path_eval
#print axioms CharTwo.PhaseTwo.AC.path_eval
#check @CharTwo.PhaseTwo.AC.path_constant
#print axioms CharTwo.PhaseTwo.AC.path_constant
#check @CharTwo.PhaseTwo.AC.path_linear
#print axioms CharTwo.PhaseTwo.AC.path_linear
#check @CharTwo.PhaseTwo.AC.path_bound
#print axioms CharTwo.PhaseTwo.AC.path_bound
#check @CharTwo.PhaseTwo.AC.coneFunctions
#print axioms CharTwo.PhaseTwo.AC.coneFunctions
#check @CharTwo.PhaseTwo.AC.mem_coneFunctions
#print axioms CharTwo.PhaseTwo.AC.mem_coneFunctions
#check @CharTwo.PhaseTwo.AC.regularAt
#print axioms CharTwo.PhaseTwo.AC.regularAt
#check @CharTwo.PhaseTwo.AC.regular_scalar
#print axioms CharTwo.PhaseTwo.AC.regular_scalar
#check @CharTwo.PhaseTwo.AC.regular_product
#print axioms CharTwo.PhaseTwo.AC.regular_product
#check @CharTwo.PhaseTwo.AC.coefficient_obstruction
#print axioms CharTwo.PhaseTwo.AC.coefficient_obstruction
#check @CharTwo.PhaseTwo.AC.RegularCoefficients
#print axioms CharTwo.PhaseTwo.AC.RegularCoefficients
#check @CharTwo.PhaseTwo.AC.regularCoefficients_of_cotangent
#print axioms CharTwo.PhaseTwo.AC.regularCoefficients_of_cotangent
#check @CharTwo.PhaseTwo.AC.regular_of_coefficients
#print axioms CharTwo.PhaseTwo.AC.regular_of_coefficients
#check @CharTwo.PhaseTwo.AC.cone_ext
#print axioms CharTwo.PhaseTwo.AC.cone_ext
#check @CharTwo.PhaseTwo.AC.involution_ext
#print axioms CharTwo.PhaseTwo.AC.involution_ext
#check @CharTwo.PhaseTwo.AC.Pullback
#print axioms CharTwo.PhaseTwo.AC.Pullback
#check @CharTwo.PhaseTwo.AC.exists_pullback
#print axioms CharTwo.PhaseTwo.AC.exists_pullback
#check @CharTwo.PhaseTwo.AC.Pullback.injective
#print axioms CharTwo.PhaseTwo.AC.Pullback.injective
#check @CharTwo.PhaseTwo.AC.Pullback.square
#print axioms CharTwo.PhaseTwo.AC.Pullback.square
#check @CharTwo.PhaseTwo.AC.Pullback.equivariant
#print axioms CharTwo.PhaseTwo.AC.Pullback.equivariant
#check @CharTwo.PhaseTwo.AC.Pullback.iso
#print axioms CharTwo.PhaseTwo.AC.Pullback.iso
#check @CharTwo.PhaseTwo.AC.jet
#print axioms CharTwo.PhaseTwo.AC.jet
#check @CharTwo.PhaseTwo.AC.jet_eval
#print axioms CharTwo.PhaseTwo.AC.jet_eval
#check @CharTwo.PhaseTwo.AC.jet_product
#print axioms CharTwo.PhaseTwo.AC.jet_product
#check @CharTwo.PhaseTwo.AC.all_of_jet
#print axioms CharTwo.PhaseTwo.AC.all_of_jet
#check @PhaseTwo.SquarePair.exponential
#print axioms PhaseTwo.SquarePair.exponential
#check @PhaseTwo.SquarePair.logarithm
#print axioms PhaseTwo.SquarePair.logarithm
#check @PhaseTwo.SquarePair.forward_closed
#print axioms PhaseTwo.SquarePair.forward_closed
#check @PhaseTwo.SquarePair.backward_closed
#print axioms PhaseTwo.SquarePair.backward_closed
#check @PhaseTwo.SquarePair.points_closed
#print axioms PhaseTwo.SquarePair.points_closed
#check @PhaseTwo.SquarePair.points_symm_closed
#print axioms PhaseTwo.SquarePair.points_symm_closed
#check @PhaseTwo.SquarePair.paired_base
#print axioms PhaseTwo.SquarePair.paired_base
#check @PhaseTwo.SquarePair.paired_lift
#print axioms PhaseTwo.SquarePair.paired_lift
#check @PhaseTwo.SquarePair.paired_geometric
#print axioms PhaseTwo.SquarePair.paired_geometric
#check @PhaseTwo.SquarePair.points_base
#print axioms PhaseTwo.SquarePair.points_base
#check @PhaseTwo.OrbitField.ConeForm
#print axioms PhaseTwo.OrbitField.ConeForm
#check @PhaseTwo.OrbitField.GroupForm
#print axioms PhaseTwo.OrbitField.GroupForm
#check @PhaseTwo.OrbitField.Forms
#print axioms PhaseTwo.OrbitField.Forms
#check @PhaseTwo.OrbitField.cone_eq
#print axioms PhaseTwo.OrbitField.cone_eq
#check @PhaseTwo.OrbitField.ConeForm.presentation
#print axioms PhaseTwo.OrbitField.ConeForm.presentation
#check @PhaseTwo.OrbitField.GroupForm.presentation
#print axioms PhaseTwo.OrbitField.GroupForm.presentation
#check @PhaseTwo.OrbitField.ConeForm.prime
#print axioms PhaseTwo.OrbitField.ConeForm.prime
#check @PhaseTwo.OrbitField.GroupForm.prime
#print axioms PhaseTwo.OrbitField.GroupForm.prime
#check @PhaseTwo.OrbitField.Result
#print axioms PhaseTwo.OrbitField.Result
#check @PhaseTwo.OrbitField.Presentation.result
#print axioms PhaseTwo.OrbitField.Presentation.result
#check @PhaseTwo.OrbitField.Result.onto
#print axioms PhaseTwo.OrbitField.Result.onto
#check @PhaseTwo.SquarePair.cone_equivariant
#print axioms PhaseTwo.SquarePair.cone_equivariant
#check @PhaseTwo.SquarePair.group_equivariant
#print axioms PhaseTwo.SquarePair.group_equivariant
#check @PhaseTwo.SquarePair.Paired.act
#print axioms PhaseTwo.SquarePair.Paired.act
#check @PhaseTwo.SquarePair.points_act
#print axioms PhaseTwo.SquarePair.points_act
#check @PhaseTwo.SquarePair.points_symm_act
#print axioms PhaseTwo.SquarePair.points_symm_act
#check @PhaseTwo.OrbitField.paired_orbit
#print axioms PhaseTwo.OrbitField.paired_orbit
#check @PhaseTwo.OrbitField.pull_forward
#print axioms PhaseTwo.OrbitField.pull_forward
#check @PhaseTwo.OrbitField.pull_backward
#print axioms PhaseTwo.OrbitField.pull_backward
#check @PhaseTwo.OrbitField.Forms.forward_mem
#print axioms PhaseTwo.OrbitField.Forms.forward_mem
#check @PhaseTwo.OrbitField.Forms.backward_mem
#print axioms PhaseTwo.OrbitField.Forms.backward_mem
#check @PhaseTwo.OrbitField.Forms.on_mem
#print axioms PhaseTwo.OrbitField.Forms.on_mem
#check @PhaseTwo.OrbitField.Forms.cone_comap
#print axioms PhaseTwo.OrbitField.Forms.cone_comap
#check @PhaseTwo.OrbitField.Forms.group_comap
#print axioms PhaseTwo.OrbitField.Forms.group_comap
#check @PhaseTwo.OrbitField.Forms.order_iff
#print axioms PhaseTwo.OrbitField.Forms.order_iff
#check @PhaseTwo.OrbitFieldSplit.IsGeometric
#print axioms PhaseTwo.OrbitFieldSplit.IsGeometric
#check @PhaseTwo.OrbitFieldSplit.Simultaneous
#print axioms PhaseTwo.OrbitFieldSplit.Simultaneous
#check @PhaseTwo.OrbitFieldSplit.Simultaneous.square
#print axioms PhaseTwo.OrbitFieldSplit.Simultaneous.square
#check @PhaseTwo.OrbitFieldSplit.Simultaneous.geometric
#print axioms PhaseTwo.OrbitFieldSplit.Simultaneous.geometric
#check @PhaseTwo.OrbitFieldSplit.IsGeometric.rational
#print axioms PhaseTwo.OrbitFieldSplit.IsGeometric.rational
#check @PhaseTwo.OrbitFieldSplit.Simultaneous.rational
#print axioms PhaseTwo.OrbitFieldSplit.Simultaneous.rational
#check @PhaseTwo.LineField.scales_derivation
#print axioms PhaseTwo.LineField.scales_derivation
#check @PhaseTwo.LineField.scales_square
#print axioms PhaseTwo.LineField.scales_square
#check @PhaseTwo.LineField.scalePoint
#print axioms PhaseTwo.LineField.scalePoint
#check @PhaseTwo.LineField.scalePoint_vector
#print axioms PhaseTwo.LineField.scalePoint_vector
#check @PhaseTwo.LineField.scale_one
#print axioms PhaseTwo.LineField.scale_one
#check @PhaseTwo.LineField.scale_map
#print axioms PhaseTwo.LineField.scale_map
#check @PhaseTwo.LineField.atNull
#print axioms PhaseTwo.LineField.atNull
#check @PhaseTwo.LineField.atNull_vector
#print axioms PhaseTwo.LineField.atNull_vector
#check @PhaseTwo.LineField.nullPoints
#print axioms PhaseTwo.LineField.nullPoints
#check @PhaseTwo.LineField.scale_null
#print axioms PhaseTwo.LineField.scale_null
#check @PhaseTwo.LineField.extendNull
#print axioms PhaseTwo.LineField.extendNull
#check @PhaseTwo.LineField.extendNull_apply
#print axioms PhaseTwo.LineField.extendNull_apply
#check @PhaseTwo.LineField.extendNull_vector
#print axioms PhaseTwo.LineField.extendNull_vector
#check @PhaseTwo.LineField.scale_base
#print axioms PhaseTwo.LineField.scale_base
#check @PhaseTwo.OrbitField.geometric_cone
#print axioms PhaseTwo.OrbitField.geometric_cone
#check @PhaseTwo.OrbitField.geometric_group
#print axioms PhaseTwo.OrbitField.geometric_group
#check @PhaseTwo.OrbitField.cone_rational
#print axioms PhaseTwo.OrbitField.cone_rational
#check @PhaseTwo.OrbitField.group_rational
#print axioms PhaseTwo.OrbitField.group_rational
#check @PhaseTwo.OrbitField.forms_rational
#print axioms PhaseTwo.OrbitField.forms_rational
#check @PhaseTwo.OrbitField.ConeForm.restriction
#print axioms PhaseTwo.OrbitField.ConeForm.restriction
#check @PhaseTwo.OrbitField.GroupForm.restriction
#print axioms PhaseTwo.OrbitField.GroupForm.restriction
#check @PhaseTwo.OrbitField.ConeForm.result
#print axioms PhaseTwo.OrbitField.ConeForm.result
#check @PhaseTwo.OrbitField.GroupForm.result
#print axioms PhaseTwo.OrbitField.GroupForm.result
#check @PhaseTwo.OrbitField.Face
#print axioms PhaseTwo.OrbitField.Face
#check @PhaseTwo.OrbitField.Forms.face
#print axioms PhaseTwo.OrbitField.Forms.face
#check @PhaseTwo.OrbitField.Forms.dim
#print axioms PhaseTwo.OrbitField.Forms.dim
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
