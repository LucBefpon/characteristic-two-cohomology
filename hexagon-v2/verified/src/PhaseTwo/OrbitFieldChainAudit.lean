import PhaseTwo.OrbitFieldChainRight
import PhaseTwo.OrbitFieldChainSquares
import PhaseTwo.OrbitFieldChainIntersection
import PhaseTwo.OrbitFieldChainBase
import PhaseTwo.OrbitFieldChainDetect
import PhaseTwo.OrbitFieldChainRoots
import PhaseTwo.OrbitFieldChainEqualizer
import PhaseTwo.OrbitFieldChainSubgroup
import PhaseTwo.OrbitFieldChainDisplay
import PhaseTwo.OrbitFieldChainStable
import PhaseTwo.OrbitFieldChain
import PhaseTwo.OrbitFieldChainImage
import PhaseTwo.OrbitFieldChainDominant
import PhaseTwo.OrbitFieldChainFrobenius
import PhaseTwo.OrbitFieldChainCut
import PhaseTwo.OrbitFieldChainObserved
import PhaseTwo.OrbitFieldChainObservedAll
import PhaseTwo.OrbitFieldChainHeight
import PhaseTwo.OrbitFieldChainCoefficients
import PhaseTwo.OrbitFieldChainCriterion
import PhaseTwo.OrbitFieldChainSharp
import PhaseTwo.OrbitFieldChainImageScalar
import PhaseTwo.OrbitFieldChainImageBase
import PhaseTwo.OrbitFieldChainTwistRadical
import PhaseTwo.OrbitFieldChainGeometricImage
import PhaseTwo.OrbitFieldChainIntegral
import PhaseTwo.OrbitFieldChainSmooth
import PhaseTwo.OrbitFieldChainCanonical
import PhaseTwo.OrbitFieldChainPaired
import PhaseTwo.OrbitFieldChainForms
import PhaseTwo.OrbitFieldChainSplitting

open PhaseTwo.OrbitFieldChain

#check @PhaseTwo.OrbitFieldChain.right
#print axioms PhaseTwo.OrbitFieldChain.right
#check @PhaseTwo.OrbitFieldChain.right_mono
#print axioms PhaseTwo.OrbitFieldChain.right_mono
#check @PhaseTwo.OrbitFieldChain.right_iff
#print axioms PhaseTwo.OrbitFieldChain.right_iff
#check @PhaseTwo.OrbitFieldChain.orbit_right
#print axioms PhaseTwo.OrbitFieldChain.orbit_right
#check @PhaseTwo.OrbitFieldChain.left
#print axioms PhaseTwo.OrbitFieldChain.left
#check @PhaseTwo.OrbitFieldChain.test
#print axioms PhaseTwo.OrbitFieldChain.test
#check @PhaseTwo.OrbitFieldChain.test_mem
#print axioms PhaseTwo.OrbitFieldChain.test_mem
#check @PhaseTwo.OrbitFieldChain.right_test
#print axioms PhaseTwo.OrbitFieldChain.right_test
#check @PhaseTwo.OrbitFieldChain.relative
#print axioms PhaseTwo.OrbitFieldChain.relative
#check @PhaseTwo.OrbitFieldChain.square_mem
#print axioms PhaseTwo.OrbitFieldChain.square_mem
#check @PhaseTwo.OrbitFieldChain.relative_le
#print axioms PhaseTwo.OrbitFieldChain.relative_le
#check @PhaseTwo.OrbitFieldChain.relative_mono
#print axioms PhaseTwo.OrbitFieldChain.relative_mono
#check @PhaseTwo.OrbitFieldChain.relative_span
#print axioms PhaseTwo.OrbitFieldChain.relative_span
#check @PhaseTwo.OrbitFieldChain.relative_map
#print axioms PhaseTwo.OrbitFieldChain.relative_map
#check @PhaseTwo.OrbitFieldChain.relative_inf
#print axioms PhaseTwo.OrbitFieldChain.relative_inf
#check @PhaseTwo.OrbitFieldChain.relative_perfect
#print axioms PhaseTwo.OrbitFieldChain.relative_perfect
#check @PhaseTwo.OrbitFieldChain.pull
#print axioms PhaseTwo.OrbitFieldChain.pull
#check @PhaseTwo.OrbitFieldChain.image
#print axioms PhaseTwo.OrbitFieldChain.image
#check @PhaseTwo.OrbitFieldChain.invariant
#print axioms PhaseTwo.OrbitFieldChain.invariant
#check @PhaseTwo.OrbitFieldChain.fullRight
#print axioms PhaseTwo.OrbitFieldChain.fullRight
#check @PhaseTwo.OrbitFieldChain.redRight
#print axioms PhaseTwo.OrbitFieldChain.redRight
#check @PhaseTwo.OrbitFieldChain.pull_injective
#print axioms PhaseTwo.OrbitFieldChain.pull_injective
#check @PhaseTwo.OrbitFieldChain.pull_res
#print axioms PhaseTwo.OrbitFieldChain.pull_res
#check @PhaseTwo.OrbitFieldChain.image_eq
#print axioms PhaseTwo.OrbitFieldChain.image_eq
#check @PhaseTwo.OrbitFieldChain.invariant_le
#print axioms PhaseTwo.OrbitFieldChain.invariant_le
#check @PhaseTwo.OrbitFieldChain.image_le
#print axioms PhaseTwo.OrbitFieldChain.image_le
#check @PhaseTwo.OrbitFieldChain.full_le
#print axioms PhaseTwo.OrbitFieldChain.full_le
#check @PhaseTwo.OrbitFieldChain.invariant_square
#print axioms PhaseTwo.OrbitFieldChain.invariant_square
#check @PhaseTwo.OrbitFieldChain.invariant_of_square
#print axioms PhaseTwo.OrbitFieldChain.invariant_of_square
#check @PhaseTwo.OrbitFieldChain.intersection
#print axioms PhaseTwo.OrbitFieldChain.intersection
#check @PhaseTwo.OrbitFieldChain.coordinate_squares
#print axioms PhaseTwo.OrbitFieldChain.coordinate_squares
#check @PhaseTwo.OrbitFieldChain.incl_squares
#print axioms PhaseTwo.OrbitFieldChain.incl_squares
#check @PhaseTwo.OrbitFieldChain.sum_sq
#print axioms PhaseTwo.OrbitFieldChain.sum_sq
#check @PhaseTwo.OrbitFieldChain.relative_of_root
#print axioms PhaseTwo.OrbitFieldChain.relative_of_root
#check @PhaseTwo.OrbitFieldChain.square_of_root
#print axioms PhaseTwo.OrbitFieldChain.square_of_root
#check @PhaseTwo.OrbitFieldChain.squares_iff
#print axioms PhaseTwo.OrbitFieldChain.squares_iff
#check @PhaseTwo.OrbitFieldChain.detect
#print axioms PhaseTwo.OrbitFieldChain.detect
#check @PhaseTwo.OrbitFieldChain.kills_radical
#print axioms PhaseTwo.OrbitFieldChain.kills_radical
#check @PhaseTwo.OrbitFieldChain.right_detect
#print axioms PhaseTwo.OrbitFieldChain.right_detect
#check @PhaseTwo.OrbitFieldChain.right_geometric
#print axioms PhaseTwo.OrbitFieldChain.right_geometric
#check @PhaseTwo.OrbitFieldChain.right_roots
#print axioms PhaseTwo.OrbitFieldChain.right_roots
#check @PhaseTwo.OrbitFieldChain.right_lower
#print axioms PhaseTwo.OrbitFieldChain.right_lower
#check @PhaseTwo.OrbitFieldChain.geometric_square
#print axioms PhaseTwo.OrbitFieldChain.geometric_square
#check @PhaseTwo.OrbitFieldChain.slice_root
#print axioms PhaseTwo.OrbitFieldChain.slice_root
#check @PhaseTwo.OrbitFieldChain.relative_equalizer
#print axioms PhaseTwo.OrbitFieldChain.relative_equalizer
#check @PhaseTwo.OrbitFieldChain.right_equalizer
#print axioms PhaseTwo.OrbitFieldChain.right_equalizer
#check @PhaseTwo.OrbitFieldChain.universal
#print axioms PhaseTwo.OrbitFieldChain.universal
#check @PhaseTwo.OrbitFieldChain.universal_mem
#print axioms PhaseTwo.OrbitFieldChain.universal_mem
#check @PhaseTwo.OrbitFieldChain.recover
#print axioms PhaseTwo.OrbitFieldChain.recover
#check @PhaseTwo.OrbitFieldChain.rad_inv
#print axioms PhaseTwo.OrbitFieldChain.rad_inv
#check @PhaseTwo.OrbitFieldChain.rad_one
#print axioms PhaseTwo.OrbitFieldChain.rad_one
#check @PhaseTwo.OrbitFieldChain.rad_mul
#print axioms PhaseTwo.OrbitFieldChain.rad_mul
#check @PhaseTwo.OrbitFieldChain.reduction
#print axioms PhaseTwo.OrbitFieldChain.reduction
#check @PhaseTwo.OrbitFieldChain.reduction_kernel
#print axioms PhaseTwo.OrbitFieldChain.reduction_kernel
#check @PhaseTwo.OrbitFieldChain.reduction_fixed
#print axioms PhaseTwo.OrbitFieldChain.reduction_fixed
#check @PhaseTwo.OrbitFieldChain.Display
#print axioms PhaseTwo.OrbitFieldChain.Display
#check @PhaseTwo.OrbitFieldChain.lift_from_ambient
#print axioms PhaseTwo.OrbitFieldChain.lift_from_ambient
#check @PhaseTwo.OrbitFieldChain.display
#print axioms PhaseTwo.OrbitFieldChain.display
#check @PhaseTwo.OrbitFieldChain.closure_stabilizer
#print axioms PhaseTwo.OrbitFieldChain.closure_stabilizer
#check @PhaseTwo.OrbitFieldChain.Geometric
#print axioms PhaseTwo.OrbitFieldChain.Geometric
#check @PhaseTwo.OrbitFieldChain.geometric_of_perfect
#print axioms PhaseTwo.OrbitFieldChain.geometric_of_perfect
#check @PhaseTwo.OrbitFieldChain.geometric_extends
#print axioms PhaseTwo.OrbitFieldChain.geometric_extends
#check @PhaseTwo.OrbitFieldChain.Display.relative_eq
#print axioms PhaseTwo.OrbitFieldChain.Display.relative_eq
#check @PhaseTwo.OrbitFieldChain.Display.chain
#print axioms PhaseTwo.OrbitFieldChain.Display.chain
#check @PhaseTwo.OrbitFieldChain.Display.perfect
#print axioms PhaseTwo.OrbitFieldChain.Display.perfect
#check @PhaseTwo.OrbitFieldChain.full_cone
#print axioms PhaseTwo.OrbitFieldChain.full_cone
#check @PhaseTwo.OrbitFieldChain.full_group
#print axioms PhaseTwo.OrbitFieldChain.full_group
#check @PhaseTwo.OrbitFieldChain.cone
#print axioms PhaseTwo.OrbitFieldChain.cone
#check @PhaseTwo.OrbitFieldChain.group
#print axioms PhaseTwo.OrbitFieldChain.group
#check @PhaseTwo.OrbitFieldChain.cone_geometric
#print axioms PhaseTwo.OrbitFieldChain.cone_geometric
#check @PhaseTwo.OrbitFieldChain.group_geometric
#print axioms PhaseTwo.OrbitFieldChain.group_geometric
#check @PhaseTwo.OrbitFieldChain.tensor_injective
#print axioms PhaseTwo.OrbitFieldChain.tensor_injective
#check @PhaseTwo.OrbitFieldChain.imageIdeal
#print axioms PhaseTwo.OrbitFieldChain.imageIdeal
#check @PhaseTwo.OrbitFieldChain.projection
#print axioms PhaseTwo.OrbitFieldChain.projection
#check @PhaseTwo.OrbitFieldChain.factor
#print axioms PhaseTwo.OrbitFieldChain.factor
#check @PhaseTwo.OrbitFieldChain.factor_apply
#print axioms PhaseTwo.OrbitFieldChain.factor_apply
#check @PhaseTwo.OrbitFieldChain.factor_injective
#print axioms PhaseTwo.OrbitFieldChain.factor_injective
#check @PhaseTwo.OrbitFieldChain.image_comul
#print axioms PhaseTwo.OrbitFieldChain.image_comul
#check @PhaseTwo.OrbitFieldChain.image_counit
#print axioms PhaseTwo.OrbitFieldChain.image_counit
#check @PhaseTwo.OrbitFieldChain.image_inv
#print axioms PhaseTwo.OrbitFieldChain.image_inv
#check @PhaseTwo.OrbitFieldChain.imageGroup
#print axioms PhaseTwo.OrbitFieldChain.imageGroup
#check @PhaseTwo.OrbitFieldChain.imageInclusion
#print axioms PhaseTwo.OrbitFieldChain.imageInclusion
#check @PhaseTwo.OrbitFieldChain.image_closed
#print axioms PhaseTwo.OrbitFieldChain.image_closed
#check @PhaseTwo.OrbitFieldChain.schemeImage
#print axioms PhaseTwo.OrbitFieldChain.schemeImage
#check @PhaseTwo.OrbitFieldChain.schemeImage_ideal
#print axioms PhaseTwo.OrbitFieldChain.schemeImage_ideal
#check @PhaseTwo.OrbitFieldChain.dominant
#print axioms PhaseTwo.OrbitFieldChain.dominant
#check @PhaseTwo.OrbitFieldChain.dominant_comp
#print axioms PhaseTwo.OrbitFieldChain.dominant_comp
#check @PhaseTwo.OrbitFieldChain.image_ideal
#print axioms PhaseTwo.OrbitFieldChain.image_ideal
#check @PhaseTwo.OrbitFieldChain.pull_fixed
#print axioms PhaseTwo.OrbitFieldChain.pull_fixed
#check @PhaseTwo.OrbitFieldChain.dominant_fixed
#print axioms PhaseTwo.OrbitFieldChain.dominant_fixed
#check @PhaseTwo.OrbitFieldChain.dominant_scheme
#print axioms PhaseTwo.OrbitFieldChain.dominant_scheme
#check @PhaseTwo.OrbitFieldChain.dominant_map
#print axioms PhaseTwo.OrbitFieldChain.dominant_map
#check @PhaseTwo.OrbitFieldChain.twistSubgroup
#print axioms PhaseTwo.OrbitFieldChain.twistSubgroup
#check @PhaseTwo.OrbitFieldChain.twistRight
#print axioms PhaseTwo.OrbitFieldChain.twistRight
#check @PhaseTwo.OrbitFieldChain.twist_ideal
#print axioms PhaseTwo.OrbitFieldChain.twist_ideal
#check @PhaseTwo.OrbitFieldChain.twist_fixed
#print axioms PhaseTwo.OrbitFieldChain.twist_fixed
#check @PhaseTwo.OrbitFieldChain.Display.twist
#print axioms PhaseTwo.OrbitFieldChain.Display.twist
#check @PhaseTwo.OrbitFieldChain.Display.twist_mem
#print axioms PhaseTwo.OrbitFieldChain.Display.twist_mem
#check @PhaseTwo.OrbitFieldChain.Display.twistEquiv
#print axioms PhaseTwo.OrbitFieldChain.Display.twistEquiv
#check @PhaseTwo.OrbitFieldChain.Display.twistEquiv_pull
#print axioms PhaseTwo.OrbitFieldChain.Display.twistEquiv_pull
#check @PhaseTwo.OrbitFieldChain.cut
#print axioms PhaseTwo.OrbitFieldChain.cut
#check @PhaseTwo.OrbitFieldChain.cut_mem
#print axioms PhaseTwo.OrbitFieldChain.cut_mem
#check @PhaseTwo.OrbitFieldChain.cut_le
#print axioms PhaseTwo.OrbitFieldChain.cut_le
#check @PhaseTwo.OrbitFieldChain.cut_mono
#print axioms PhaseTwo.OrbitFieldChain.cut_mono
#check @PhaseTwo.OrbitFieldChain.cut_right
#print axioms PhaseTwo.OrbitFieldChain.cut_right
#check @PhaseTwo.OrbitFieldChain.Observed
#print axioms PhaseTwo.OrbitFieldChain.Observed
#check @PhaseTwo.OrbitFieldChain.observed_row
#print axioms PhaseTwo.OrbitFieldChain.observed_row
#check @PhaseTwo.OrbitFieldChain.pull_invariant
#print axioms PhaseTwo.OrbitFieldChain.pull_invariant
#check @PhaseTwo.OrbitFieldChain.cut_pull
#print axioms PhaseTwo.OrbitFieldChain.cut_pull
#check @PhaseTwo.OrbitFieldChain.Observed.of_translate
#print axioms PhaseTwo.OrbitFieldChain.Observed.of_translate
#check @PhaseTwo.OrbitFieldChain.observed_covered
#print axioms PhaseTwo.OrbitFieldChain.observed_covered
#check @PhaseTwo.OrbitFieldChain.observed_cone
#print axioms PhaseTwo.OrbitFieldChain.observed_cone
#check @PhaseTwo.OrbitFieldChain.observed_group
#print axioms PhaseTwo.OrbitFieldChain.observed_group
#check @PhaseTwo.OrbitFieldChain.HeightOne
#print axioms PhaseTwo.OrbitFieldChain.HeightOne
#check @PhaseTwo.OrbitFieldChain.height_one
#print axioms PhaseTwo.OrbitFieldChain.height_one
#check @PhaseTwo.OrbitFieldChain.HeightOne.descend
#print axioms PhaseTwo.OrbitFieldChain.HeightOne.descend
#check @PhaseTwo.OrbitFieldChain.height_of_observed
#print axioms PhaseTwo.OrbitFieldChain.height_of_observed
#check @PhaseTwo.OrbitFieldChain.right_extension
#print axioms PhaseTwo.OrbitFieldChain.right_extension
#check @PhaseTwo.OrbitFieldChain.relative_right_extension
#print axioms PhaseTwo.OrbitFieldChain.relative_right_extension
#check @PhaseTwo.OrbitFieldChain.coefficient_invariant
#print axioms PhaseTwo.OrbitFieldChain.coefficient_invariant
#check @PhaseTwo.OrbitFieldChain.geometric_right
#print axioms PhaseTwo.OrbitFieldChain.geometric_right
#check @PhaseTwo.OrbitFieldChain.radical_base
#print axioms PhaseTwo.OrbitFieldChain.radical_base
#check @PhaseTwo.OrbitFieldChain.reduction_reduced
#print axioms PhaseTwo.OrbitFieldChain.reduction_reduced
#check @PhaseTwo.OrbitFieldChain.cone_height
#print axioms PhaseTwo.OrbitFieldChain.cone_height
#check @PhaseTwo.OrbitFieldChain.cone_criterion
#print axioms PhaseTwo.OrbitFieldChain.cone_criterion
#check @PhaseTwo.OrbitFieldChain.group_height
#print axioms PhaseTwo.OrbitFieldChain.group_height
#check @PhaseTwo.OrbitFieldChain.group_criterion
#print axioms PhaseTwo.OrbitFieldChain.group_criterion
#check @PhaseTwo.OrbitFieldChain.closed_iso
#print axioms PhaseTwo.OrbitFieldChain.closed_iso
#check @PhaseTwo.OrbitFieldChain.iso_pull
#print axioms PhaseTwo.OrbitFieldChain.iso_pull
#check @PhaseTwo.OrbitFieldChain.imageIdeal_iso
#print axioms PhaseTwo.OrbitFieldChain.imageIdeal_iso
#check @PhaseTwo.OrbitFieldChain.imageIdeal_scalar
#print axioms PhaseTwo.OrbitFieldChain.imageIdeal_scalar
#check @PhaseTwo.OrbitFieldChain.imageIdeal_scalar_comp
#print axioms PhaseTwo.OrbitFieldChain.imageIdeal_scalar_comp
#check @PhaseTwo.OrbitFieldChain.twist_scalar_ideal
#print axioms PhaseTwo.OrbitFieldChain.twist_scalar_ideal
#check @PhaseTwo.OrbitFieldChain.twist_scalar
#print axioms PhaseTwo.OrbitFieldChain.twist_scalar
#check @PhaseTwo.OrbitFieldChain.radicalTwist
#print axioms PhaseTwo.OrbitFieldChain.radicalTwist
#check @PhaseTwo.OrbitFieldChain.radicalTwist_le
#print axioms PhaseTwo.OrbitFieldChain.radicalTwist_le
#check @PhaseTwo.OrbitFieldChain.twist_square
#print axioms PhaseTwo.OrbitFieldChain.twist_square
#check @PhaseTwo.OrbitFieldChain.reduced_twist
#print axioms PhaseTwo.OrbitFieldChain.reduced_twist
#check @PhaseTwo.OrbitFieldChain.twist_eq
#print axioms PhaseTwo.OrbitFieldChain.twist_eq
#check @PhaseTwo.OrbitFieldChain.twist_kernel
#print axioms PhaseTwo.OrbitFieldChain.twist_kernel
#check @PhaseTwo.OrbitFieldChain.twist_closed
#print axioms PhaseTwo.OrbitFieldChain.twist_closed
#check @PhaseTwo.OrbitFieldChain.twist_iso
#print axioms PhaseTwo.OrbitFieldChain.twist_iso
#check @PhaseTwo.OrbitFieldChain.geometric_iso
#print axioms PhaseTwo.OrbitFieldChain.geometric_iso
#check @PhaseTwo.OrbitFieldChain.geometric_domain
#print axioms PhaseTwo.OrbitFieldChain.geometric_domain
#check @PhaseTwo.OrbitFieldChain.IntegralImage
#print axioms PhaseTwo.OrbitFieldChain.IntegralImage
#check @PhaseTwo.OrbitFieldChain.image_finite
#print axioms PhaseTwo.OrbitFieldChain.image_finite
#check @PhaseTwo.OrbitFieldChain.IntegralImage.smooth
#print axioms PhaseTwo.OrbitFieldChain.IntegralImage.smooth
#check @PhaseTwo.OrbitFieldChain.IntegralImage.connected
#print axioms PhaseTwo.OrbitFieldChain.IntegralImage.connected
#check @PhaseTwo.OrbitFieldChain.IntegralImage.domain
#print axioms PhaseTwo.OrbitFieldChain.IntegralImage.domain
#check @PhaseTwo.OrbitFieldChain.cone_prime
#print axioms PhaseTwo.OrbitFieldChain.cone_prime
#check @PhaseTwo.OrbitFieldChain.group_prime
#print axioms PhaseTwo.OrbitFieldChain.group_prime
#check @PhaseTwo.OrbitFieldChain.cone_integral
#print axioms PhaseTwo.OrbitFieldChain.cone_integral
#check @PhaseTwo.OrbitFieldChain.cone_image
#print axioms PhaseTwo.OrbitFieldChain.cone_image
#check @PhaseTwo.OrbitFieldChain.group_integral
#print axioms PhaseTwo.OrbitFieldChain.group_integral
#check @PhaseTwo.OrbitFieldChain.group_image
#print axioms PhaseTwo.OrbitFieldChain.group_image
#check @PhaseTwo.OrbitFieldChain.subgroup_ext
#print axioms PhaseTwo.OrbitFieldChain.subgroup_ext
#check @PhaseTwo.OrbitFieldChain.IntegralImage.prime
#print axioms PhaseTwo.OrbitFieldChain.IntegralImage.prime
#check @PhaseTwo.OrbitFieldChain.IntegralImage.reduced_image
#print axioms PhaseTwo.OrbitFieldChain.IntegralImage.reduced_image
#check @PhaseTwo.OrbitFieldChain.IntegralImage.reduced_twist
#print axioms PhaseTwo.OrbitFieldChain.IntegralImage.reduced_twist
#check @PhaseTwo.OrbitFieldChain.IntegralImage.same
#print axioms PhaseTwo.OrbitFieldChain.IntegralImage.same
#check @PhaseTwo.OrbitFieldChain.paired_radical
#print axioms PhaseTwo.OrbitFieldChain.paired_radical
#check @PhaseTwo.OrbitFieldChain.paired_geometric
#print axioms PhaseTwo.OrbitFieldChain.paired_geometric
#check @PhaseTwo.OrbitFieldChain.paired_subgroup
#print axioms PhaseTwo.OrbitFieldChain.paired_subgroup
#check @PhaseTwo.OrbitFieldChain.paired_twist
#print axioms PhaseTwo.OrbitFieldChain.paired_twist
#check @PhaseTwo.OrbitFieldChain.paired_invariant
#print axioms PhaseTwo.OrbitFieldChain.paired_invariant
#check @PhaseTwo.OrbitFieldChain.paired_chain
#print axioms PhaseTwo.OrbitFieldChain.paired_chain
#check @PhaseTwo.OrbitFieldChain.cone_ring
#print axioms PhaseTwo.OrbitFieldChain.cone_ring
#check @PhaseTwo.OrbitFieldChain.group_ring
#print axioms PhaseTwo.OrbitFieldChain.group_ring
#check @PhaseTwo.OrbitFieldChain.coneEquiv
#print axioms PhaseTwo.OrbitFieldChain.coneEquiv
#check @PhaseTwo.OrbitFieldChain.groupEquiv
#print axioms PhaseTwo.OrbitFieldChain.groupEquiv
#check @PhaseTwo.OrbitFieldChain.coneEquiv_pull
#print axioms PhaseTwo.OrbitFieldChain.coneEquiv_pull
#check @PhaseTwo.OrbitFieldChain.groupEquiv_pull
#print axioms PhaseTwo.OrbitFieldChain.groupEquiv_pull
#check @PhaseTwo.OrbitFieldChain.splitting_pull
#print axioms PhaseTwo.OrbitFieldChain.splitting_pull
#check @PhaseTwo.OrbitFieldChain.splitting_unique
#print axioms PhaseTwo.OrbitFieldChain.splitting_unique
#check @PhaseTwo.OrbitFieldChain.splitting_twist
#print axioms PhaseTwo.OrbitFieldChain.splitting_twist
#check @PhaseTwo.OrbitFieldChain.splitting_eq
#print axioms PhaseTwo.OrbitFieldChain.splitting_eq
