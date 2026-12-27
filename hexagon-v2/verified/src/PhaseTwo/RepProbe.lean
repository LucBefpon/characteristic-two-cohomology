import PhaseTwo.OrbitFieldGradedLocalAbsolute
import PhaseTwo.OrbitFieldGradedLocalAscend
import PhaseTwo.OrbitFieldGradedLocalBase
import PhaseTwo.OrbitFieldGradedLocalCoefficients
import PhaseTwo.OrbitFieldGradedLocalComparison
import PhaseTwo.OrbitFieldGradedLocalCompletion
import PhaseTwo.OrbitFieldGradedLocalDescend
import PhaseTwo.OrbitFieldGradedLocalDomain
import PhaseTwo.OrbitFieldGradedLocalExtend
import PhaseTwo.OrbitFieldGradedLocalFiber
import PhaseTwo.OrbitFieldGradedLocalFinite
import PhaseTwo.OrbitFieldGradedLocalFirst
import PhaseTwo.OrbitFieldGradedLocalFirstFields
import PhaseTwo.OrbitFieldGradedLocalFormal
import PhaseTwo.OrbitFieldGradedLocalFormalMarks
import PhaseTwo.OrbitFieldGradedLocalGenerated
import PhaseTwo.OrbitFieldGradedLocalGeometric
import PhaseTwo.OrbitFieldGradedLocalHalf
import PhaseTwo.OrbitFieldGradedLocalIntegration
import PhaseTwo.OrbitFieldGradedLocalIso
import PhaseTwo.OrbitFieldGradedLocalJet
import PhaseTwo.OrbitFieldGradedLocalJets
import PhaseTwo.OrbitFieldGradedLocalLinearIso
import PhaseTwo.OrbitFieldGradedLocalMarks
import PhaseTwo.OrbitFieldGradedLocalNilMarks
import PhaseTwo.OrbitFieldGradedLocalNilRoots
import PhaseTwo.OrbitFieldGradedLocalNilStable
import PhaseTwo.OrbitFieldGradedLocalNilTower
import PhaseTwo.OrbitFieldGradedLocalParameter
import PhaseTwo.OrbitFieldGradedLocalPolynomial
import PhaseTwo.OrbitFieldGradedLocalProfile
import PhaseTwo.OrbitFieldGradedLocalProject
import PhaseTwo.OrbitFieldGradedLocalRealized
import PhaseTwo.OrbitFieldGradedLocalReducedIso
import PhaseTwo.OrbitFieldGradedLocalReducedPart
import PhaseTwo.OrbitFieldGradedLocalReduction
import PhaseTwo.OrbitFieldGradedLocalRegularJet
import PhaseTwo.OrbitFieldGradedLocalRegularMarks
import PhaseTwo.OrbitFieldGradedLocalRegularity
import PhaseTwo.OrbitFieldGradedLocalRoot
import PhaseTwo.OrbitFieldGradedLocalRootChange
import PhaseTwo.OrbitFieldGradedLocalRootCriterion
import PhaseTwo.OrbitFieldGradedLocalRootDescent
import PhaseTwo.OrbitFieldGradedLocalRootFunctor
import PhaseTwo.OrbitFieldGradedLocalRootOrbit
import PhaseTwo.OrbitFieldGradedLocalRootPair
import PhaseTwo.OrbitFieldGradedLocalRootPoints
import PhaseTwo.OrbitFieldGradedLocalRootRange
import PhaseTwo.OrbitFieldGradedLocalScope
import PhaseTwo.OrbitFieldGradedLocalSmooth
import PhaseTwo.OrbitFieldGradedLocalSmoothForm
import PhaseTwo.OrbitFieldGradedLocalSmoothOpen
import PhaseTwo.OrbitFieldGradedLocalSmoothOrbit
import PhaseTwo.OrbitFieldGradedLocalSquareBasis
import PhaseTwo.OrbitFieldGradedLocalSquareCriterion
import PhaseTwo.OrbitFieldGradedLocalSquareDomain
import PhaseTwo.OrbitFieldGradedLocalSquareGrade
import PhaseTwo.OrbitFieldGradedLocalSquareIso
import PhaseTwo.OrbitFieldGradedLocalSquareLift
import PhaseTwo.OrbitFieldGradedLocalSquareMarks
import PhaseTwo.OrbitFieldGradedLocalSquareTest
import PhaseTwo.OrbitFieldGradedLocalSquares
import PhaseTwo.OrbitFieldGradedLocalTower
import PhaseTwo.OrbitFieldGradedLocalTransport
#check @PhaseTwo.OrbitFieldGradedLocal.Integrates.full
#print axioms PhaseTwo.OrbitFieldGradedLocal.Integrates.full
#check @PhaseTwo.OrbitFieldGradedLocal.Integrates.scalar
#print axioms PhaseTwo.OrbitFieldGradedLocal.Integrates.scalar
#check @PhaseTwo.OrbitFieldGradedLocal.Integrates.domain
#print axioms PhaseTwo.OrbitFieldGradedLocal.Integrates.domain
#check @PhaseTwo.OrbitFieldGradedLocal.absolute_graded
#print axioms PhaseTwo.OrbitFieldGradedLocal.absolute_graded
#check @PhaseTwo.OrbitFieldGradedLocal.ascends_part
#print axioms PhaseTwo.OrbitFieldGradedLocal.ascends_part
#check @PhaseTwo.OrbitFieldGradedLocal.Comparison.ascend
#print axioms PhaseTwo.OrbitFieldGradedLocal.Comparison.ascend
#check @PhaseTwo.OrbitFieldGradedLocal.adicMap
#print axioms PhaseTwo.OrbitFieldGradedLocal.adicMap
#check @PhaseTwo.OrbitFieldGradedLocal.adic_extends
#print axioms PhaseTwo.OrbitFieldGradedLocal.adic_extends
#check @PhaseTwo.OrbitFieldGradedLocal.gradedEquiv
#print axioms PhaseTwo.OrbitFieldGradedLocal.gradedEquiv
#check @PhaseTwo.OrbitFieldGradedLocal.gradedEquiv_tmul
#print axioms PhaseTwo.OrbitFieldGradedLocal.gradedEquiv_tmul
#check @PhaseTwo.OrbitFieldGradedLocal.gradedEquiv_term
#print axioms PhaseTwo.OrbitFieldGradedLocal.gradedEquiv_term
#check @PhaseTwo.OrbitFieldGradedLocal.gradedEquiv_proj
#print axioms PhaseTwo.OrbitFieldGradedLocal.gradedEquiv_proj
#check @PhaseTwo.OrbitFieldGradedLocal.gradedEquiv_piece
#print axioms PhaseTwo.OrbitFieldGradedLocal.gradedEquiv_piece
#check @PhaseTwo.OrbitFieldGradedLocal.Defined
#print axioms PhaseTwo.OrbitFieldGradedLocal.Defined
#check @PhaseTwo.OrbitFieldGradedLocal.defined_top
#print axioms PhaseTwo.OrbitFieldGradedLocal.defined_top
#check @PhaseTwo.OrbitFieldGradedLocal.Defined.coefficients
#print axioms PhaseTwo.OrbitFieldGradedLocal.Defined.coefficients
#check @PhaseTwo.OrbitFieldGradedLocal.family
#print axioms PhaseTwo.OrbitFieldGradedLocal.family
#check @PhaseTwo.OrbitFieldGradedLocal.part
#print axioms PhaseTwo.OrbitFieldGradedLocal.part
#check @PhaseTwo.OrbitFieldGradedLocal.Comparison
#print axioms PhaseTwo.OrbitFieldGradedLocal.Comparison
#check @PhaseTwo.OrbitFieldGradedLocal.Comparison.zero
#print axioms PhaseTwo.OrbitFieldGradedLocal.Comparison.zero
#check @PhaseTwo.OrbitFieldGradedLocal.Comparison.radical
#print axioms PhaseTwo.OrbitFieldGradedLocal.Comparison.radical
#check @PhaseTwo.OrbitFieldGradedLocal.Comparison.nil_iff
#print axioms PhaseTwo.OrbitFieldGradedLocal.Comparison.nil_iff
#check @PhaseTwo.OrbitFieldGradedLocal.Comparison.maps
#print axioms PhaseTwo.OrbitFieldGradedLocal.Comparison.maps
#check @PhaseTwo.OrbitFieldGradedLocal.Comparison.onPart
#print axioms PhaseTwo.OrbitFieldGradedLocal.Comparison.onPart
#check @PhaseTwo.OrbitFieldGradedLocal.Comparison.onto_part
#print axioms PhaseTwo.OrbitFieldGradedLocal.Comparison.onto_part
#check @PhaseTwo.OrbitFieldGradedLocal.Comparison.first
#print axioms PhaseTwo.OrbitFieldGradedLocal.Comparison.first
#check @PhaseTwo.OrbitFieldGradedLocal.Comparison.iso
#print axioms PhaseTwo.OrbitFieldGradedLocal.Comparison.iso
#check @PhaseTwo.OrbitFieldGradedLocal.Comparison.iso_mk
#print axioms PhaseTwo.OrbitFieldGradedLocal.Comparison.iso_mk
#check @PhaseTwo.OrbitFieldGradedLocal.Comparison.homogeneous
#print axioms PhaseTwo.OrbitFieldGradedLocal.Comparison.homogeneous
#check @PhaseTwo.OrbitFieldGradedLocal.completion
#print axioms PhaseTwo.OrbitFieldGradedLocal.completion
#check @PhaseTwo.OrbitFieldGradedLocal.projectJet
#print axioms PhaseTwo.OrbitFieldGradedLocal.projectJet
#check @PhaseTwo.OrbitFieldGradedLocal.complete
#print axioms PhaseTwo.OrbitFieldGradedLocal.complete
#check @PhaseTwo.OrbitFieldGradedLocal.project_complete
#print axioms PhaseTwo.OrbitFieldGradedLocal.project_complete
#check @PhaseTwo.OrbitFieldGradedLocal.completion_limit
#print axioms PhaseTwo.OrbitFieldGradedLocal.completion_limit
#check @PhaseTwo.OrbitFieldGradedLocal.Coordinated.complete
#print axioms PhaseTwo.OrbitFieldGradedLocal.Coordinated.complete
#check @PhaseTwo.OrbitFieldGradedLocal.Coordinated.project
#print axioms PhaseTwo.OrbitFieldGradedLocal.Coordinated.project
#check @PhaseTwo.OrbitFieldGradedLocal.Coordinated.filtered
#print axioms PhaseTwo.OrbitFieldGradedLocal.Coordinated.filtered
#check @PhaseTwo.OrbitFieldGradedLocal.Comparison.descend
#print axioms PhaseTwo.OrbitFieldGradedLocal.Comparison.descend
#check @PhaseTwo.OrbitFieldGradedLocal.domain_vertex
#print axioms PhaseTwo.OrbitFieldGradedLocal.domain_vertex
#check @PhaseTwo.OrbitFieldGradedLocal.domain_product
#print axioms PhaseTwo.OrbitFieldGradedLocal.domain_product
#check @PhaseTwo.OrbitFieldGradedLocal.domain_from_models
#print axioms PhaseTwo.OrbitFieldGradedLocal.domain_from_models
#check @PhaseTwo.OrbitFieldGradedLocal.domain_at
#print axioms PhaseTwo.OrbitFieldGradedLocal.domain_at
#check @PhaseTwo.OrbitFieldGradedLocal.extend
#print axioms PhaseTwo.OrbitFieldGradedLocal.extend
#check @PhaseTwo.OrbitFieldGradedLocal.extend_up
#print axioms PhaseTwo.OrbitFieldGradedLocal.extend_up
#check @PhaseTwo.OrbitFieldGradedLocal.restrict_exists
#print axioms PhaseTwo.OrbitFieldGradedLocal.restrict_exists
#check @PhaseTwo.OrbitFieldGradedLocal.Glue
#print axioms PhaseTwo.OrbitFieldGradedLocal.Glue
#check @PhaseTwo.OrbitFieldGradedLocal.Glue.swap
#print axioms PhaseTwo.OrbitFieldGradedLocal.Glue.swap
#check @PhaseTwo.OrbitFieldGradedLocal.glue_exists
#print axioms PhaseTwo.OrbitFieldGradedLocal.glue_exists
#check @PhaseTwo.OrbitFieldGradedLocal.Glue.left
#print axioms PhaseTwo.OrbitFieldGradedLocal.Glue.left
#check @PhaseTwo.OrbitFieldGradedLocal.tangent_finite
#print axioms PhaseTwo.OrbitFieldGradedLocal.tangent_finite
#check @PhaseTwo.OrbitFieldGradedLocal.Realizes
#print axioms PhaseTwo.OrbitFieldGradedLocal.Realizes
#check @PhaseTwo.OrbitFieldGradedLocal.Comparison.finite
#print axioms PhaseTwo.OrbitFieldGradedLocal.Comparison.finite
#check @PhaseTwo.OrbitFieldGradedLocal.Comparison.galois_of_defined
#print axioms PhaseTwo.OrbitFieldGradedLocal.Comparison.galois_of_defined
#check @PhaseTwo.OrbitFieldGradedLocal.Comparison.galois
#print axioms PhaseTwo.OrbitFieldGradedLocal.Comparison.galois
#check @PhaseTwo.OrbitFieldGradedLocal.ground_map
#print axioms PhaseTwo.OrbitFieldGradedLocal.ground_map
#check @PhaseTwo.OrbitFieldGradedLocal.GroundFirst
#print axioms PhaseTwo.OrbitFieldGradedLocal.GroundFirst
#check @PhaseTwo.OrbitFieldGradedLocal.GroundFirst.map
#print axioms PhaseTwo.OrbitFieldGradedLocal.GroundFirst.map
#check @PhaseTwo.OrbitFieldGradedLocal.Comparison.ground
#print axioms PhaseTwo.OrbitFieldGradedLocal.Comparison.ground
#check @PhaseTwo.OrbitFieldGradedLocal.Comparison.realizes_iff
#print axioms PhaseTwo.OrbitFieldGradedLocal.Comparison.realizes_iff
#check @PhaseTwo.OrbitFieldGradedLocal.Comparison.galois_iff
#print axioms PhaseTwo.OrbitFieldGradedLocal.Comparison.galois_iff
#check @PhaseTwo.OrbitFieldGradedLocal.Defined.ground
#print axioms PhaseTwo.OrbitFieldGradedLocal.Defined.ground
#check @PhaseTwo.OrbitFieldGradedLocal.SquareFirst
#print axioms PhaseTwo.OrbitFieldGradedLocal.SquareFirst
#check @PhaseTwo.OrbitFieldGradedLocal.GroundFirst.square
#print axioms PhaseTwo.OrbitFieldGradedLocal.GroundFirst.square
#check @PhaseTwo.OrbitFieldGradedLocal.Comparison.ground_iff
#print axioms PhaseTwo.OrbitFieldGradedLocal.Comparison.ground_iff
#check @PhaseTwo.OrbitFieldGradedLocal.Comparison.square_iff
#print axioms PhaseTwo.OrbitFieldGradedLocal.Comparison.square_iff
#check @PhaseTwo.OrbitFieldGradedLocal.Comparison.pure_iff
#print axioms PhaseTwo.OrbitFieldGradedLocal.Comparison.pure_iff
#check @PhaseTwo.OrbitFieldGradedLocal.realized_of_equiv
#print axioms PhaseTwo.OrbitFieldGradedLocal.realized_of_equiv
#check @PhaseTwo.OrbitFieldGradedLocal.Formal
#print axioms PhaseTwo.OrbitFieldGradedLocal.Formal
#check @PhaseTwo.OrbitFieldGradedLocal.Realized.formal
#print axioms PhaseTwo.OrbitFieldGradedLocal.Realized.formal
#check @PhaseTwo.OrbitFieldGradedLocal.regular_formal
#print axioms PhaseTwo.OrbitFieldGradedLocal.regular_formal
#check @PhaseTwo.OrbitFieldGradedLocal.formal_equiv
#print axioms PhaseTwo.OrbitFieldGradedLocal.formal_equiv
#check @PhaseTwo.OrbitFieldGradedLocal.formal_marks
#print axioms PhaseTwo.OrbitFieldGradedLocal.formal_marks
#check @PhaseTwo.OrbitFieldGradedLocal.dense_formal
#print axioms PhaseTwo.OrbitFieldGradedLocal.dense_formal
#check @PhaseTwo.OrbitFieldGradedLocal.geometric_formal
#print axioms PhaseTwo.OrbitFieldGradedLocal.geometric_formal
#check @PhaseTwo.OrbitFieldGradedLocal.term_generated
#print axioms PhaseTwo.OrbitFieldGradedLocal.term_generated
#check @PhaseTwo.OrbitFieldGradedLocal.generated
#print axioms PhaseTwo.OrbitFieldGradedLocal.generated
#check @PhaseTwo.OrbitFieldGradedLocal.geometric
#print axioms PhaseTwo.OrbitFieldGradedLocal.geometric
#check @PhaseTwo.OrbitFieldGradedLocal.over_closed
#print axioms PhaseTwo.OrbitFieldGradedLocal.over_closed
#check @PhaseTwo.OrbitFieldGradedLocal.geometric_iso
#print axioms PhaseTwo.OrbitFieldGradedLocal.geometric_iso
#check @PhaseTwo.OrbitFieldGradedLocal.half_projection
#print axioms PhaseTwo.OrbitFieldGradedLocal.half_projection
#check @PhaseTwo.OrbitFieldGradedLocal.half_projection_sq
#print axioms PhaseTwo.OrbitFieldGradedLocal.half_projection_sq
#check @PhaseTwo.OrbitFieldGradedLocal.defined_of_ground_sq
#print axioms PhaseTwo.OrbitFieldGradedLocal.defined_of_ground_sq
#check @PhaseTwo.OrbitFieldGradedLocal.ground_sq_of_defined
#print axioms PhaseTwo.OrbitFieldGradedLocal.ground_sq_of_defined
#check @PhaseTwo.OrbitFieldGradedLocal.Integrates
#print axioms PhaseTwo.OrbitFieldGradedLocal.Integrates
#check @PhaseTwo.OrbitFieldGradedLocal.Integrates.unique
#print axioms PhaseTwo.OrbitFieldGradedLocal.Integrates.unique
#check @PhaseTwo.OrbitFieldGradedLocal.Integrates.marks
#print axioms PhaseTwo.OrbitFieldGradedLocal.Integrates.marks
#check @PhaseTwo.OrbitFieldGradedLocal.maps_ideals
#print axioms PhaseTwo.OrbitFieldGradedLocal.maps_ideals
#check @PhaseTwo.OrbitFieldGradedLocal.closureEquiv
#print axioms PhaseTwo.OrbitFieldGradedLocal.closureEquiv
#check @PhaseTwo.OrbitFieldGradedLocal.closureEquiv_apply
#print axioms PhaseTwo.OrbitFieldGradedLocal.closureEquiv_apply
#check @PhaseTwo.OrbitFieldGradedLocal.closureEquiv_integrates
#print axioms PhaseTwo.OrbitFieldGradedLocal.closureEquiv_integrates
#check @PhaseTwo.OrbitFieldGradedLocal.closureEquiv_rational
#print axioms PhaseTwo.OrbitFieldGradedLocal.closureEquiv_rational
#check @PhaseTwo.OrbitFieldGradedLocal.integration
#print axioms PhaseTwo.OrbitFieldGradedLocal.integration
#check @PhaseTwo.OrbitFieldGradedLocal.graded_bijective
#print axioms PhaseTwo.OrbitFieldGradedLocal.graded_bijective
#check @PhaseTwo.OrbitFieldGradedLocal.gradedIso
#print axioms PhaseTwo.OrbitFieldGradedLocal.gradedIso
#check @PhaseTwo.OrbitFieldGradedLocal.gradedIso_term
#print axioms PhaseTwo.OrbitFieldGradedLocal.gradedIso_term
#check @PhaseTwo.OrbitFieldGradedLocal.gradedIso_preserves
#print axioms PhaseTwo.OrbitFieldGradedLocal.gradedIso_preserves
#check @PhaseTwo.OrbitFieldGradedLocal.gradedIso_image
#print axioms PhaseTwo.OrbitFieldGradedLocal.gradedIso_image
#check @PhaseTwo.OrbitFieldGradedLocal.scaleIso
#print axioms PhaseTwo.OrbitFieldGradedLocal.scaleIso
#check @PhaseTwo.OrbitFieldGradedLocal.scaleIso_tmul
#print axioms PhaseTwo.OrbitFieldGradedLocal.scaleIso_tmul
#check @PhaseTwo.OrbitFieldGradedLocal.scaleIso_image
#print axioms PhaseTwo.OrbitFieldGradedLocal.scaleIso_image
#check @PhaseTwo.OrbitFieldGradedLocal.scaleIso_graded
#print axioms PhaseTwo.OrbitFieldGradedLocal.scaleIso_graded
#check @PhaseTwo.OrbitFieldGradedLocal.jet_equiv
#print axioms PhaseTwo.OrbitFieldGradedLocal.jet_equiv
#check @PhaseTwo.OrbitFieldGradedLocal.filtered_strict
#print axioms PhaseTwo.OrbitFieldGradedLocal.filtered_strict
#check @PhaseTwo.OrbitFieldGradedLocal.filtered_dense
#print axioms PhaseTwo.OrbitFieldGradedLocal.filtered_dense
#check @PhaseTwo.OrbitFieldGradedLocal.filtered_jets
#print axioms PhaseTwo.OrbitFieldGradedLocal.filtered_jets
#check @PhaseTwo.OrbitFieldGradedLocal.jet_of_graded
#print axioms PhaseTwo.OrbitFieldGradedLocal.jet_of_graded
#check @PhaseTwo.OrbitFieldGradedLocal.jet_iff_graded
#print axioms PhaseTwo.OrbitFieldGradedLocal.jet_iff_graded
#check @PhaseTwo.OrbitFieldGradedLocal.cut
#print axioms PhaseTwo.OrbitFieldGradedLocal.cut
#check @PhaseTwo.OrbitFieldGradedLocal.cut_jet
#print axioms PhaseTwo.OrbitFieldGradedLocal.cut_jet
#check @PhaseTwo.OrbitFieldGradedLocal.Coordinated
#print axioms PhaseTwo.OrbitFieldGradedLocal.Coordinated
#check @PhaseTwo.OrbitFieldGradedLocal.Realized.jets
#print axioms PhaseTwo.OrbitFieldGradedLocal.Realized.jets
#check @PhaseTwo.OrbitFieldGradedLocal.respects_of_linear
#print axioms PhaseTwo.OrbitFieldGradedLocal.respects_of_linear
#check @PhaseTwo.OrbitFieldGradedLocal.ext_linear
#print axioms PhaseTwo.OrbitFieldGradedLocal.ext_linear
#check @PhaseTwo.OrbitFieldGradedLocal.linear_iso
#print axioms PhaseTwo.OrbitFieldGradedLocal.linear_iso
#check @PhaseTwo.OrbitFieldGradedLocal.geometric_profile
#print axioms PhaseTwo.OrbitFieldGradedLocal.geometric_profile
#check @PhaseTwo.OrbitFieldGradedLocal.profile
#print axioms PhaseTwo.OrbitFieldGradedLocal.profile
#check @PhaseTwo.OrbitFieldGradedLocal.profile_scalar
#print axioms PhaseTwo.OrbitFieldGradedLocal.profile_scalar
#check @PhaseTwo.OrbitFieldGradedLocal.finite_comparison
#print axioms PhaseTwo.OrbitFieldGradedLocal.finite_comparison
#check @PhaseTwo.OrbitFieldGradedLocal.galois_comparison
#print axioms PhaseTwo.OrbitFieldGradedLocal.galois_comparison
#check @PhaseTwo.OrbitFieldGradedLocal.extend_comparison
#print axioms PhaseTwo.OrbitFieldGradedLocal.extend_comparison
#check @PhaseTwo.OrbitFieldGradedLocal.geometric_squares
#print axioms PhaseTwo.OrbitFieldGradedLocal.geometric_squares
#check @PhaseTwo.OrbitFieldGradedLocal.finite_reduction
#print axioms PhaseTwo.OrbitFieldGradedLocal.finite_reduction
#check @PhaseTwo.OrbitFieldGradedLocal.stable_of_comparison
#print axioms PhaseTwo.OrbitFieldGradedLocal.stable_of_comparison
#check @PhaseTwo.OrbitFieldGradedLocal.domain_of_separable
#print axioms PhaseTwo.OrbitFieldGradedLocal.domain_of_separable
#check @PhaseTwo.OrbitFieldGradedLocal.domain_perfect
#print axioms PhaseTwo.OrbitFieldGradedLocal.domain_perfect
#check @PhaseTwo.OrbitFieldGradedLocal.finite_reduced_comparison
#print axioms PhaseTwo.OrbitFieldGradedLocal.finite_reduced_comparison
#check @PhaseTwo.OrbitFieldGradedLocal.galois_reduced_comparison
#print axioms PhaseTwo.OrbitFieldGradedLocal.galois_reduced_comparison
#check @PhaseTwo.OrbitFieldGradedLocal.nil_map_le
#print axioms PhaseTwo.OrbitFieldGradedLocal.nil_map_le
#check @PhaseTwo.OrbitFieldGradedLocal.nil_roots
#print axioms PhaseTwo.OrbitFieldGradedLocal.nil_roots
#check @PhaseTwo.OrbitFieldGradedLocal.nil_separable
#print axioms PhaseTwo.OrbitFieldGradedLocal.nil_separable
#check @PhaseTwo.OrbitFieldGradedLocal.GeometricSquares
#print axioms PhaseTwo.OrbitFieldGradedLocal.GeometricSquares
#check @PhaseTwo.OrbitFieldGradedLocal.NilStable
#print axioms PhaseTwo.OrbitFieldGradedLocal.NilStable
#check @PhaseTwo.OrbitFieldGradedLocal.stable_roots_closed
#print axioms PhaseTwo.OrbitFieldGradedLocal.stable_roots_closed
#check @PhaseTwo.OrbitFieldGradedLocal.stable_of_roots
#print axioms PhaseTwo.OrbitFieldGradedLocal.stable_of_roots
#check @PhaseTwo.OrbitFieldGradedLocal.roots
#print axioms PhaseTwo.OrbitFieldGradedLocal.roots
#check @PhaseTwo.OrbitFieldGradedLocal.roots_square
#print axioms PhaseTwo.OrbitFieldGradedLocal.roots_square
#check @PhaseTwo.OrbitFieldGradedLocal.nil_stable
#print axioms PhaseTwo.OrbitFieldGradedLocal.nil_stable
#check @PhaseTwo.OrbitFieldGradedLocal.up_comp
#print axioms PhaseTwo.OrbitFieldGradedLocal.up_comp
#check @PhaseTwo.OrbitFieldGradedLocal.nil_trans
#print axioms PhaseTwo.OrbitFieldGradedLocal.nil_trans
#check @PhaseTwo.OrbitFieldGradedLocal.nil_down
#print axioms PhaseTwo.OrbitFieldGradedLocal.nil_down
#check @PhaseTwo.OrbitFieldGradedLocal.nil_finite
#print axioms PhaseTwo.OrbitFieldGradedLocal.nil_finite
#check @PhaseTwo.OrbitFieldGradedLocal.zeroPoint
#print axioms PhaseTwo.OrbitFieldGradedLocal.zeroPoint
#check @PhaseTwo.OrbitFieldGradedLocal.zero_rank
#print axioms PhaseTwo.OrbitFieldGradedLocal.zero_rank
#check @PhaseTwo.OrbitFieldGradedLocal.variableClass
#print axioms PhaseTwo.OrbitFieldGradedLocal.variableClass
#check @PhaseTwo.OrbitFieldGradedLocal.parameters
#print axioms PhaseTwo.OrbitFieldGradedLocal.parameters
#check @PhaseTwo.OrbitFieldGradedLocal.regular_parameters
#print axioms PhaseTwo.OrbitFieldGradedLocal.regular_parameters
#check @PhaseTwo.OrbitFieldGradedLocal.Regular
#print axioms PhaseTwo.OrbitFieldGradedLocal.Regular
#check @PhaseTwo.OrbitFieldGradedLocal.local_le_tangent
#print axioms PhaseTwo.OrbitFieldGradedLocal.local_le_tangent
#check @PhaseTwo.OrbitFieldGradedLocal.evaluate
#print axioms PhaseTwo.OrbitFieldGradedLocal.evaluate
#check @PhaseTwo.OrbitFieldGradedLocal.evaluate_X
#print axioms PhaseTwo.OrbitFieldGradedLocal.evaluate_X
#check @PhaseTwo.OrbitFieldGradedLocal.evaluate_surjective
#print axioms PhaseTwo.OrbitFieldGradedLocal.evaluate_surjective
#check @PhaseTwo.OrbitFieldGradedLocal.evaluate_injective
#print axioms PhaseTwo.OrbitFieldGradedLocal.evaluate_injective
#check @PhaseTwo.OrbitFieldGradedLocal.polynomialIso
#print axioms PhaseTwo.OrbitFieldGradedLocal.polynomialIso
#check @PhaseTwo.OrbitFieldGradedLocal.Profile
#print axioms PhaseTwo.OrbitFieldGradedLocal.Profile
#check @PhaseTwo.OrbitFieldGradedLocal.Profile.pull
#print axioms PhaseTwo.OrbitFieldGradedLocal.Profile.pull
#check @PhaseTwo.OrbitFieldGradedLocal.Comparison.profile
#print axioms PhaseTwo.OrbitFieldGradedLocal.Comparison.profile
#check @PhaseTwo.OrbitFieldGradedLocal.profile_down
#print axioms PhaseTwo.OrbitFieldGradedLocal.profile_down
#check @PhaseTwo.OrbitFieldGradedLocal.profile_ground
#print axioms PhaseTwo.OrbitFieldGradedLocal.profile_ground
#check @PhaseTwo.OrbitFieldGradedLocal.project
#print axioms PhaseTwo.OrbitFieldGradedLocal.project
#check @PhaseTwo.OrbitFieldGradedLocal.project_tmul
#print axioms PhaseTwo.OrbitFieldGradedLocal.project_tmul
#check @PhaseTwo.OrbitFieldGradedLocal.project_mem
#print axioms PhaseTwo.OrbitFieldGradedLocal.project_mem
#check @PhaseTwo.OrbitFieldGradedLocal.project_of_part
#print axioms PhaseTwo.OrbitFieldGradedLocal.project_of_part
#check @PhaseTwo.OrbitFieldGradedLocal.project_fixed
#print axioms PhaseTwo.OrbitFieldGradedLocal.project_fixed
#check @PhaseTwo.OrbitFieldGradedLocal.projected_square
#print axioms PhaseTwo.OrbitFieldGradedLocal.projected_square
#check @PhaseTwo.OrbitFieldGradedLocal.part_sq_iff
#print axioms PhaseTwo.OrbitFieldGradedLocal.part_sq_iff
#check @PhaseTwo.OrbitFieldGradedLocal.first_commutes
#print axioms PhaseTwo.OrbitFieldGradedLocal.first_commutes
#check @PhaseTwo.OrbitFieldGradedLocal.Realized
#print axioms PhaseTwo.OrbitFieldGradedLocal.Realized
#check @PhaseTwo.OrbitFieldGradedLocal.Realized.localIso
#print axioms PhaseTwo.OrbitFieldGradedLocal.Realized.localIso
#check @PhaseTwo.OrbitFieldGradedLocal.realized_of_basis
#print axioms PhaseTwo.OrbitFieldGradedLocal.realized_of_basis
#check @PhaseTwo.OrbitFieldGradedLocal.regular_realized
#print axioms PhaseTwo.OrbitFieldGradedLocal.regular_realized
#check @PhaseTwo.OrbitFieldGradedLocal.GeometricDomain
#print axioms PhaseTwo.OrbitFieldGradedLocal.GeometricDomain
#check @PhaseTwo.OrbitFieldGradedLocal.ReducedDomain
#print axioms PhaseTwo.OrbitFieldGradedLocal.ReducedDomain
#check @PhaseTwo.OrbitFieldGradedLocal.FreshIso
#print axioms PhaseTwo.OrbitFieldGradedLocal.FreshIso
#check @PhaseTwo.OrbitFieldGradedLocal.ScalarIso
#print axioms PhaseTwo.OrbitFieldGradedLocal.ScalarIso
#check @PhaseTwo.OrbitFieldGradedLocal.Comparison.fresh
#print axioms PhaseTwo.OrbitFieldGradedLocal.Comparison.fresh
#check @PhaseTwo.OrbitFieldGradedLocal.Comparison.scalar
#print axioms PhaseTwo.OrbitFieldGradedLocal.Comparison.scalar
#check @PhaseTwo.OrbitFieldGradedLocal.reducedPart
#print axioms PhaseTwo.OrbitFieldGradedLocal.reducedPart
#check @PhaseTwo.OrbitFieldGradedLocal.reducedPart_base
#print axioms PhaseTwo.OrbitFieldGradedLocal.reducedPart_base
#check @PhaseTwo.OrbitFieldGradedLocal.Comparison.afterReduction
#print axioms PhaseTwo.OrbitFieldGradedLocal.Comparison.afterReduction
#check @PhaseTwo.OrbitFieldGradedLocal.Comparison.afterReduction_input
#print axioms PhaseTwo.OrbitFieldGradedLocal.Comparison.afterReduction_input
#check @PhaseTwo.OrbitFieldGradedLocal.Comparison.afterReduction_image
#print axioms PhaseTwo.OrbitFieldGradedLocal.Comparison.afterReduction_image
#check @PhaseTwo.OrbitFieldGradedLocal.Comparison.afterStable
#print axioms PhaseTwo.OrbitFieldGradedLocal.Comparison.afterStable
#check @PhaseTwo.OrbitFieldGradedLocal.Comparison.afterStable_input
#print axioms PhaseTwo.OrbitFieldGradedLocal.Comparison.afterStable_input
#check @PhaseTwo.OrbitFieldGradedLocal.Comparison.afterStable_image
#print axioms PhaseTwo.OrbitFieldGradedLocal.Comparison.afterStable_image
#check @PhaseTwo.OrbitFieldGradedLocal.reduceInput
#print axioms PhaseTwo.OrbitFieldGradedLocal.reduceInput
#check @PhaseTwo.OrbitFieldGradedLocal.reduceInput_surj
#print axioms PhaseTwo.OrbitFieldGradedLocal.reduceInput_surj
#check @PhaseTwo.OrbitFieldGradedLocal.reduced_isReduced
#print axioms PhaseTwo.OrbitFieldGradedLocal.reduced_isReduced
#check @PhaseTwo.OrbitFieldGradedLocal.reduceMap
#print axioms PhaseTwo.OrbitFieldGradedLocal.reduceMap
#check @PhaseTwo.OrbitFieldGradedLocal.reduceMap_tmul
#print axioms PhaseTwo.OrbitFieldGradedLocal.reduceMap_tmul
#check @PhaseTwo.OrbitFieldGradedLocal.reduceMap_input
#print axioms PhaseTwo.OrbitFieldGradedLocal.reduceMap_input
#check @PhaseTwo.OrbitFieldGradedLocal.reduceMap_surj
#print axioms PhaseTwo.OrbitFieldGradedLocal.reduceMap_surj
#check @PhaseTwo.OrbitFieldGradedLocal.reduceMap_ker
#print axioms PhaseTwo.OrbitFieldGradedLocal.reduceMap_ker
#check @PhaseTwo.OrbitFieldGradedLocal.reduceEquiv
#print axioms PhaseTwo.OrbitFieldGradedLocal.reduceEquiv
#check @PhaseTwo.OrbitFieldGradedLocal.reduceEquiv_mk
#print axioms PhaseTwo.OrbitFieldGradedLocal.reduceEquiv_mk
#check @PhaseTwo.OrbitFieldGradedLocal.original_input
#print axioms PhaseTwo.OrbitFieldGradedLocal.original_input
#check @PhaseTwo.OrbitFieldGradedLocal.reduction_bijective
#print axioms PhaseTwo.OrbitFieldGradedLocal.reduction_bijective
#check @PhaseTwo.OrbitFieldGradedLocal.reduction_iff
#print axioms PhaseTwo.OrbitFieldGradedLocal.reduction_iff
#check @PhaseTwo.OrbitFieldGradedLocal.reducedChange
#print axioms PhaseTwo.OrbitFieldGradedLocal.reducedChange
#check @PhaseTwo.OrbitFieldGradedLocal.graded_preserves
#print axioms PhaseTwo.OrbitFieldGradedLocal.graded_preserves
#check @PhaseTwo.OrbitFieldGradedLocal.firstArrow
#print axioms PhaseTwo.OrbitFieldGradedLocal.firstArrow
#check @PhaseTwo.OrbitFieldGradedLocal.firstArrow_term
#print axioms PhaseTwo.OrbitFieldGradedLocal.firstArrow_term
#check @PhaseTwo.OrbitFieldGradedLocal.jet_of_regular
#print axioms PhaseTwo.OrbitFieldGradedLocal.jet_of_regular
#check @PhaseTwo.OrbitFieldGradedLocal.regular_iff
#print axioms PhaseTwo.OrbitFieldGradedLocal.regular_iff
#check @PhaseTwo.OrbitFieldGradedLocal.regular_graded
#print axioms PhaseTwo.OrbitFieldGradedLocal.regular_graded
#check @PhaseTwo.OrbitFieldGradedLocal.regular_domain
#print axioms PhaseTwo.OrbitFieldGradedLocal.regular_domain
#check @PhaseTwo.OrbitFieldGradedLocal.dense_regular
#print axioms PhaseTwo.OrbitFieldGradedLocal.dense_regular
#check @PhaseTwo.OrbitFieldGradedLocal.dense_graded
#print axioms PhaseTwo.OrbitFieldGradedLocal.dense_graded
#check @PhaseTwo.OrbitFieldGradedLocal.incl_comp_up
#print axioms PhaseTwo.OrbitFieldGradedLocal.incl_comp_up
#check @PhaseTwo.OrbitFieldGradedLocal.nil_closed
#print axioms PhaseTwo.OrbitFieldGradedLocal.nil_closed
#check @PhaseTwo.OrbitFieldGradedLocal.nil_arbitrary
#print axioms PhaseTwo.OrbitFieldGradedLocal.nil_arbitrary
#check @PhaseTwo.OrbitFieldGradedLocal.Comparison.nil_map
#print axioms PhaseTwo.OrbitFieldGradedLocal.Comparison.nil_map
#check @PhaseTwo.OrbitFieldGradedLocal.Comparison.nil_stable
#print axioms PhaseTwo.OrbitFieldGradedLocal.Comparison.nil_stable
#check @PhaseTwo.OrbitFieldGradedLocal.NilStable.geometric
#print axioms PhaseTwo.OrbitFieldGradedLocal.NilStable.geometric
#check @PhaseTwo.OrbitFieldGradedLocal.root_image
#print axioms PhaseTwo.OrbitFieldGradedLocal.root_image
#check @PhaseTwo.OrbitFieldGradedLocal.root_galois
#print axioms PhaseTwo.OrbitFieldGradedLocal.root_galois
#check @PhaseTwo.OrbitFieldGradedLocal.root_split
#print axioms PhaseTwo.OrbitFieldGradedLocal.root_split
#check @PhaseTwo.OrbitFieldGradedLocal.scalarArrow
#print axioms PhaseTwo.OrbitFieldGradedLocal.scalarArrow
#check @PhaseTwo.OrbitFieldGradedLocal.scalarArrow_apply
#print axioms PhaseTwo.OrbitFieldGradedLocal.scalarArrow_apply
#check @PhaseTwo.OrbitFieldGradedLocal.scalarLie
#print axioms PhaseTwo.OrbitFieldGradedLocal.scalarLie
#check @PhaseTwo.OrbitFieldGradedLocal.scalarGroup
#print axioms PhaseTwo.OrbitFieldGradedLocal.scalarGroup
#check @PhaseTwo.OrbitFieldGradedLocal.Exponential.change
#print axioms PhaseTwo.OrbitFieldGradedLocal.Exponential.change
#check @PhaseTwo.OrbitFieldGradedLocal.Logarithm.change
#print axioms PhaseTwo.OrbitFieldGradedLocal.Logarithm.change
#check @PhaseTwo.OrbitFieldGradedLocal.Exponential
#print axioms PhaseTwo.OrbitFieldGradedLocal.Exponential
#check @PhaseTwo.OrbitFieldGradedLocal.Logarithm
#print axioms PhaseTwo.OrbitFieldGradedLocal.Logarithm
#check @PhaseTwo.OrbitFieldGradedLocal.Exponential.unique
#print axioms PhaseTwo.OrbitFieldGradedLocal.Exponential.unique
#check @PhaseTwo.OrbitFieldGradedLocal.Logarithm.unique
#print axioms PhaseTwo.OrbitFieldGradedLocal.Logarithm.unique
#check @PhaseTwo.OrbitFieldGradedLocal.exponential_iff
#print axioms PhaseTwo.OrbitFieldGradedLocal.exponential_iff
#check @PhaseTwo.OrbitFieldGradedLocal.logarithm_iff
#print axioms PhaseTwo.OrbitFieldGradedLocal.logarithm_iff
#check @PhaseTwo.OrbitFieldGradedLocal.forward_relative
#print axioms PhaseTwo.OrbitFieldGradedLocal.forward_relative
#check @PhaseTwo.OrbitFieldGradedLocal.backward_relative
#print axioms PhaseTwo.OrbitFieldGradedLocal.backward_relative
#check @PhaseTwo.OrbitFieldGradedLocal.relative_at
#print axioms PhaseTwo.OrbitFieldGradedLocal.relative_at
#check @PhaseTwo.OrbitFieldGradedLocal.extended_forms
#print axioms PhaseTwo.OrbitFieldGradedLocal.extended_forms
#check @PhaseTwo.OrbitFieldGradedLocal.exponential_change_iff
#print axioms PhaseTwo.OrbitFieldGradedLocal.exponential_change_iff
#check @PhaseTwo.OrbitFieldGradedLocal.logarithm_change_iff
#print axioms PhaseTwo.OrbitFieldGradedLocal.logarithm_change_iff
#check @PhaseTwo.OrbitFieldGradedLocal.integration_change_iff
#print axioms PhaseTwo.OrbitFieldGradedLocal.integration_change_iff
#check @PhaseTwo.OrbitFieldGradedLocal.equivariant_reduced
#print axioms PhaseTwo.OrbitFieldGradedLocal.equivariant_reduced
#check @PhaseTwo.OrbitFieldGradedLocal.Exponential.rational
#print axioms PhaseTwo.OrbitFieldGradedLocal.Exponential.rational
#check @PhaseTwo.OrbitFieldGradedLocal.Logarithm.rational
#print axioms PhaseTwo.OrbitFieldGradedLocal.Logarithm.rational
#check @PhaseTwo.OrbitFieldGradedLocal.Integrates.rational
#print axioms PhaseTwo.OrbitFieldGradedLocal.Integrates.rational
#check @PhaseTwo.OrbitFieldGradedLocal.Exponential.compose
#print axioms PhaseTwo.OrbitFieldGradedLocal.Exponential.compose
#check @PhaseTwo.OrbitFieldGradedLocal.Logarithm.compose
#print axioms PhaseTwo.OrbitFieldGradedLocal.Logarithm.compose
#check @PhaseTwo.OrbitFieldGradedLocal.Integrates.log
#print axioms PhaseTwo.OrbitFieldGradedLocal.Integrates.log
#check @PhaseTwo.OrbitFieldGradedLocal.integration_iff_both
#print axioms PhaseTwo.OrbitFieldGradedLocal.integration_iff_both
#check @PhaseTwo.OrbitFieldGradedLocal.quotient_scalar
#print axioms PhaseTwo.OrbitFieldGradedLocal.quotient_scalar
#check @PhaseTwo.OrbitFieldGradedLocal.root_orbit
#print axioms PhaseTwo.OrbitFieldGradedLocal.root_orbit
#check @PhaseTwo.OrbitFieldGradedLocal.marked_model
#print axioms PhaseTwo.OrbitFieldGradedLocal.marked_model
#check @PhaseTwo.OrbitFieldGradedLocal.root_forward
#print axioms PhaseTwo.OrbitFieldGradedLocal.root_forward
#check @PhaseTwo.OrbitFieldGradedLocal.root_backward
#print axioms PhaseTwo.OrbitFieldGradedLocal.root_backward
#check @PhaseTwo.OrbitFieldGradedLocal.Exponential.evaluation
#print axioms PhaseTwo.OrbitFieldGradedLocal.Exponential.evaluation
#check @PhaseTwo.OrbitFieldGradedLocal.Logarithm.evaluation
#print axioms PhaseTwo.OrbitFieldGradedLocal.Logarithm.evaluation
#check @PhaseTwo.OrbitFieldGradedLocal.PointIntegration
#print axioms PhaseTwo.OrbitFieldGradedLocal.PointIntegration
#check @PhaseTwo.OrbitFieldGradedLocal.point_integration_iff
#print axioms PhaseTwo.OrbitFieldGradedLocal.point_integration_iff
#check @PhaseTwo.OrbitFieldGradedLocal.geometric_integration_iff
#print axioms PhaseTwo.OrbitFieldGradedLocal.geometric_integration_iff
#check @PhaseTwo.OrbitFieldGradedLocal.quotient_root_iff
#print axioms PhaseTwo.OrbitFieldGradedLocal.quotient_root_iff
#check @PhaseTwo.OrbitFieldGradedLocal.exponential_range
#print axioms PhaseTwo.OrbitFieldGradedLocal.exponential_range
#check @PhaseTwo.OrbitFieldGradedLocal.logarithm_range
#print axioms PhaseTwo.OrbitFieldGradedLocal.logarithm_range
#check @PhaseTwo.OrbitFieldGradedLocal.integration_range
#print axioms PhaseTwo.OrbitFieldGradedLocal.integration_range
#check @PhaseTwo.OrbitFieldGradedLocal.scope
#print axioms PhaseTwo.OrbitFieldGradedLocal.scope
#check @PhaseTwo.OrbitFieldGradedLocal.scope_top
#print axioms PhaseTwo.OrbitFieldGradedLocal.scope_top
#check @PhaseTwo.OrbitFieldGradedLocal.scope_finite
#print axioms PhaseTwo.OrbitFieldGradedLocal.scope_finite
#check @PhaseTwo.OrbitFieldGradedLocal.test
#print axioms PhaseTwo.OrbitFieldGradedLocal.test
#check @PhaseTwo.OrbitFieldGradedLocal.span_test
#print axioms PhaseTwo.OrbitFieldGradedLocal.span_test
#check @PhaseTwo.OrbitFieldGradedLocal.dim_chart
#print axioms PhaseTwo.OrbitFieldGradedLocal.dim_chart
#check @PhaseTwo.OrbitFieldGradedLocal.finite_tangent
#print axioms PhaseTwo.OrbitFieldGradedLocal.finite_tangent
#check @PhaseTwo.OrbitFieldGradedLocal.regular_of_smooth
#print axioms PhaseTwo.OrbitFieldGradedLocal.regular_of_smooth
#check @PhaseTwo.OrbitFieldGradedLocal.dense_lift
#print axioms PhaseTwo.OrbitFieldGradedLocal.dense_lift
#check @PhaseTwo.OrbitFieldGradedLocal.regular_form
#print axioms PhaseTwo.OrbitFieldGradedLocal.regular_form
#check @PhaseTwo.OrbitFieldGradedLocal.unit_small
#print axioms PhaseTwo.OrbitFieldGradedLocal.unit_small
#check @PhaseTwo.OrbitFieldGradedLocal.smooth_away
#print axioms PhaseTwo.OrbitFieldGradedLocal.smooth_away
#check @PhaseTwo.OrbitFieldGradedLocal.smooth_open
#print axioms PhaseTwo.OrbitFieldGradedLocal.smooth_open
#check @PhaseTwo.OrbitFieldGradedLocal.regular_jet
#print axioms PhaseTwo.OrbitFieldGradedLocal.regular_jet
#check @PhaseTwo.OrbitFieldGradedLocal.regular_base
#print axioms PhaseTwo.OrbitFieldGradedLocal.regular_base
#check @PhaseTwo.OrbitFieldGradedLocal.regular_away
#print axioms PhaseTwo.OrbitFieldGradedLocal.regular_away
#check @PhaseTwo.OrbitFieldGradedLocal.regular_dense
#print axioms PhaseTwo.OrbitFieldGradedLocal.regular_dense
#check @PhaseTwo.OrbitFieldGradedLocal.independent_squares
#print axioms PhaseTwo.OrbitFieldGradedLocal.independent_squares
#check @PhaseTwo.OrbitFieldGradedLocal.square_coord
#print axioms PhaseTwo.OrbitFieldGradedLocal.square_coord
#check @PhaseTwo.OrbitFieldGradedLocal.ground_square
#print axioms PhaseTwo.OrbitFieldGradedLocal.ground_square
#check @PhaseTwo.OrbitFieldGradedLocal.PureComparison
#print axioms PhaseTwo.OrbitFieldGradedLocal.PureComparison
#check @PhaseTwo.OrbitFieldGradedLocal.SquarePresentation
#print axioms PhaseTwo.OrbitFieldGradedLocal.SquarePresentation
#check @PhaseTwo.OrbitFieldGradedLocal.SquareLinear
#print axioms PhaseTwo.OrbitFieldGradedLocal.SquareLinear
#check @PhaseTwo.OrbitFieldGradedLocal.SquareGraded.rise
#print axioms PhaseTwo.OrbitFieldGradedLocal.SquareGraded.rise
#check @PhaseTwo.OrbitFieldGradedLocal.square_zero_ground
#print axioms PhaseTwo.OrbitFieldGradedLocal.square_zero_ground
#check @PhaseTwo.OrbitFieldGradedLocal.square_of_comparison
#print axioms PhaseTwo.OrbitFieldGradedLocal.square_of_comparison
#check @PhaseTwo.OrbitFieldGradedLocal.ground_criterion
#print axioms PhaseTwo.OrbitFieldGradedLocal.ground_criterion
#check @PhaseTwo.OrbitFieldGradedLocal.pure_criterion
#print axioms PhaseTwo.OrbitFieldGradedLocal.pure_criterion
#check @PhaseTwo.OrbitFieldGradedLocal.square_image
#print axioms PhaseTwo.OrbitFieldGradedLocal.square_image
#check @PhaseTwo.OrbitFieldGradedLocal.square_zero_of_nil
#print axioms PhaseTwo.OrbitFieldGradedLocal.square_zero_of_nil
#check @PhaseTwo.OrbitFieldGradedLocal.squares_domain
#print axioms PhaseTwo.OrbitFieldGradedLocal.squares_domain
#check @PhaseTwo.OrbitFieldGradedLocal.squares_geometric
#print axioms PhaseTwo.OrbitFieldGradedLocal.squares_geometric
#check @PhaseTwo.OrbitFieldGradedLocal.SquareGraded
#print axioms PhaseTwo.OrbitFieldGradedLocal.SquareGraded
#check @PhaseTwo.OrbitFieldGradedLocal.respect_project
#print axioms PhaseTwo.OrbitFieldGradedLocal.respect_project
#check @PhaseTwo.OrbitFieldGradedLocal.onto_project
#print axioms PhaseTwo.OrbitFieldGradedLocal.onto_project
#check @PhaseTwo.OrbitFieldGradedLocal.square_over
#print axioms PhaseTwo.OrbitFieldGradedLocal.square_over
#check @PhaseTwo.OrbitFieldGradedLocal.Comparison.squareGraded
#print axioms PhaseTwo.OrbitFieldGradedLocal.Comparison.squareGraded
#check @PhaseTwo.OrbitFieldGradedLocal.SquareGraded.comparison
#print axioms PhaseTwo.OrbitFieldGradedLocal.SquareGraded.comparison
#check @PhaseTwo.OrbitFieldGradedLocal.sqElt
#print axioms PhaseTwo.OrbitFieldGradedLocal.sqElt
#check @PhaseTwo.OrbitFieldGradedLocal.squareMap
#print axioms PhaseTwo.OrbitFieldGradedLocal.squareMap
#check @PhaseTwo.OrbitFieldGradedLocal.squareMap_surj
#print axioms PhaseTwo.OrbitFieldGradedLocal.squareMap_surj
#check @PhaseTwo.OrbitFieldGradedLocal.squareMap_sq
#print axioms PhaseTwo.OrbitFieldGradedLocal.squareMap_sq
#check @PhaseTwo.OrbitFieldGradedLocal.Comparison.square_inj
#print axioms PhaseTwo.OrbitFieldGradedLocal.Comparison.square_inj
#check @PhaseTwo.OrbitFieldGradedLocal.Comparison.squareIso
#print axioms PhaseTwo.OrbitFieldGradedLocal.Comparison.squareIso
#check @PhaseTwo.OrbitFieldGradedLocal.SquareModel
#print axioms PhaseTwo.OrbitFieldGradedLocal.SquareModel
#check @PhaseTwo.OrbitFieldGradedLocal.SquareModel.first
#print axioms PhaseTwo.OrbitFieldGradedLocal.SquareModel.first
#check @PhaseTwo.OrbitFieldGradedLocal.Comparison.square_descend
#print axioms PhaseTwo.OrbitFieldGradedLocal.Comparison.square_descend
#check @PhaseTwo.OrbitFieldGradedLocal.squareHom
#print axioms PhaseTwo.OrbitFieldGradedLocal.squareHom
#check @PhaseTwo.OrbitFieldGradedLocal.lift_squares
#print axioms PhaseTwo.OrbitFieldGradedLocal.lift_squares
#check @PhaseTwo.OrbitFieldGradedLocal.squareRise
#print axioms PhaseTwo.OrbitFieldGradedLocal.squareRise
#check @PhaseTwo.OrbitFieldGradedLocal.squareRise_apply
#print axioms PhaseTwo.OrbitFieldGradedLocal.squareRise_apply
#check @PhaseTwo.OrbitFieldGradedLocal.squareRise_on
#print axioms PhaseTwo.OrbitFieldGradedLocal.squareRise_on
#check @PhaseTwo.OrbitFieldGradedLocal.geometric_square_domain
#print axioms PhaseTwo.OrbitFieldGradedLocal.geometric_square_domain
#check @PhaseTwo.OrbitFieldGradedLocal.pure_iff
#print axioms PhaseTwo.OrbitFieldGradedLocal.pure_iff
#check @PhaseTwo.OrbitFieldGradedLocal.ground_iff
#print axioms PhaseTwo.OrbitFieldGradedLocal.ground_iff
#check @PhaseTwo.OrbitFieldGradedLocal.square_algebras
#print axioms PhaseTwo.OrbitFieldGradedLocal.square_algebras
#check @PhaseTwo.OrbitFieldGradedLocal.finite_square_algebras
#print axioms PhaseTwo.OrbitFieldGradedLocal.finite_square_algebras
#check @PhaseTwo.OrbitFieldGradedLocal.Comparison.relative_iff
#print axioms PhaseTwo.OrbitFieldGradedLocal.Comparison.relative_iff
#check @PhaseTwo.OrbitFieldGradedLocal.Comparison.relative_pure
#print axioms PhaseTwo.OrbitFieldGradedLocal.Comparison.relative_pure
#check @PhaseTwo.OrbitFieldGradedLocal.Comparison.ground_tests
#print axioms PhaseTwo.OrbitFieldGradedLocal.Comparison.ground_tests
#check @PhaseTwo.OrbitFieldGradedLocal.squareIncl
#print axioms PhaseTwo.OrbitFieldGradedLocal.squareIncl
#check @PhaseTwo.OrbitFieldGradedLocal.squares_span
#print axioms PhaseTwo.OrbitFieldGradedLocal.squares_span
#check @PhaseTwo.OrbitFieldGradedLocal.square_part
#print axioms PhaseTwo.OrbitFieldGradedLocal.square_part
#check @PhaseTwo.OrbitFieldGradedLocal.square_extends
#print axioms PhaseTwo.OrbitFieldGradedLocal.square_extends
#check @PhaseTwo.OrbitFieldGradedLocal.up
#print axioms PhaseTwo.OrbitFieldGradedLocal.up
#check @PhaseTwo.OrbitFieldGradedLocal.up_extends
#print axioms PhaseTwo.OrbitFieldGradedLocal.up_extends
#check @PhaseTwo.OrbitFieldGradedLocal.up_one
#print axioms PhaseTwo.OrbitFieldGradedLocal.up_one
#check @PhaseTwo.OrbitFieldGradedLocal.up_tmul
#print axioms PhaseTwo.OrbitFieldGradedLocal.up_tmul
#check @PhaseTwo.OrbitFieldGradedLocal.up_space
#print axioms PhaseTwo.OrbitFieldGradedLocal.up_space
#check @PhaseTwo.OrbitFieldGradedLocal.up_mem
#print axioms PhaseTwo.OrbitFieldGradedLocal.up_mem
#check @PhaseTwo.OrbitFieldGradedLocal.up_part
#print axioms PhaseTwo.OrbitFieldGradedLocal.up_part
#check @PhaseTwo.OrbitFieldGradedLocal.up_component
#print axioms PhaseTwo.OrbitFieldGradedLocal.up_component
#check @PhaseTwo.OrbitFieldGradedLocal.transport
#print axioms PhaseTwo.OrbitFieldGradedLocal.transport
#check @PhaseTwo.OrbitFieldGradedLocal.transport_apply
#print axioms PhaseTwo.OrbitFieldGradedLocal.transport_apply
#check @PhaseTwo.OrbitFieldGradedLocal.comparison
#print axioms PhaseTwo.OrbitFieldGradedLocal.comparison
#check @PhaseTwo.OrbitFieldGradedLocal.Comparison.mk
#print axioms PhaseTwo.OrbitFieldGradedLocal.Comparison.mk
#check @PhaseTwo.OrbitFieldGradedLocal.Comparison.onto
#print axioms PhaseTwo.OrbitFieldGradedLocal.Comparison.onto
#check @PhaseTwo.OrbitFieldGradedLocal.Comparison.reduced
#print axioms PhaseTwo.OrbitFieldGradedLocal.Comparison.reduced
#check @PhaseTwo.OrbitFieldGradedLocal.Comparison.kernel
#print axioms PhaseTwo.OrbitFieldGradedLocal.Comparison.kernel
#check @PhaseTwo.OrbitFieldGradedLocal.Comparison.image
#print axioms PhaseTwo.OrbitFieldGradedLocal.Comparison.image
#check @PhaseTwo.OrbitFieldGradedLocal.Comparison.linear
#print axioms PhaseTwo.OrbitFieldGradedLocal.Comparison.linear
#check @PhaseTwo.OrbitFieldGradedLocal.Profile.mk
#print axioms PhaseTwo.OrbitFieldGradedLocal.Profile.mk
#check @PhaseTwo.OrbitFieldGradedLocal.Profile.domain
#print axioms PhaseTwo.OrbitFieldGradedLocal.Profile.domain
#check @PhaseTwo.OrbitFieldGradedLocal.Profile.irreducible
#print axioms PhaseTwo.OrbitFieldGradedLocal.Profile.irreducible
#check @PhaseTwo.OrbitFieldGradedLocal.Profile.nil
#print axioms PhaseTwo.OrbitFieldGradedLocal.Profile.nil
#check @PhaseTwo.OrbitFieldGradedLocal.Profile.linear
#print axioms PhaseTwo.OrbitFieldGradedLocal.Profile.linear
#check @PhaseTwo.OrbitFieldGradedLocal.Coordinated.mk
#print axioms PhaseTwo.OrbitFieldGradedLocal.Coordinated.mk
#check @PhaseTwo.OrbitFieldGradedLocal.Coordinated.commute
#print axioms PhaseTwo.OrbitFieldGradedLocal.Coordinated.commute
#check @PhaseTwo.OrbitFieldGradedLocal.Coordinated.marked
#print axioms PhaseTwo.OrbitFieldGradedLocal.Coordinated.marked
#check @PhaseTwo.OrbitFieldGradedLocal.Coordinated.symbol
#print axioms PhaseTwo.OrbitFieldGradedLocal.Coordinated.symbol
