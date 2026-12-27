import PhaseTwo.ABComplementNorm
import PhaseTwo.ABComplementStep
import PhaseTwo.ABComplementConjugacy
import PhaseTwo.ABComplementLimit
import PhaseTwo.ABComplementFixed
import PhaseTwo.ABComplementOdd
import PhaseTwo.ABComplementDetect
import PhaseTwo.ABComplementTests
import PhaseTwo.ABComplementDecomposition
import PhaseTwo.ABComplementTransport
import PhaseTwo.ABComplementCentralizer
import PhaseTwo.ABComplementOpposite
import PhaseTwo.ABComplementCell
import PhaseTwo.ABComplementEquivalence
import PhaseTwo.ABComplementInf
import PhaseTwo.ABComplementLifting
import PhaseTwo.ABComplementCommon
import PhaseTwo.ABComplementScheme
import PhaseTwo.ABComplementGround
import PhaseTwo.ABComplementParameters
import PhaseTwo.ABComplementRay
import PhaseTwo.ABComplementPolynomial
import PhaseTwo.ABComplementScale
import PhaseTwo.ABComplementPath
import PhaseTwo.ABComplementChange
import PhaseTwo.ABComplementPunctured
import PhaseTwo.ABComplementIdentity
import PhaseTwo.ABComplementRadical
import PhaseTwo.ABComplementProduct
import PhaseTwo.ABComplementPresentation
import PhaseTwo.ABComplementClosed
import PhaseTwo.ABComplementDivisible
import PhaseTwo.ABComplementCharacters
import PhaseTwo.ABComplementFactor
import PhaseTwo.ABComplementCocharacter
import PhaseTwo.ABComplementScalar
import PhaseTwo.ABComplementScalarPath
import PhaseTwo.ABComplementScalarProduct
import PhaseTwo.ABComplementGeometric
import PhaseTwo.ABComplementRestriction
import PhaseTwo.ABComplementFiltrations

open PhaseTwo.ABComplement

#check @PhaseTwo.ABComplement.invert_odd
#print axioms PhaseTwo.ABComplement.invert_odd
#check @PhaseTwo.ABComplement.partial_product
#print axioms PhaseTwo.ABComplement.partial_product
#check @PhaseTwo.ABComplement.cyclic_step
#print axioms PhaseTwo.ABComplement.cyclic_step
#check @PhaseTwo.ABComplement.Preserves
#print axioms PhaseTwo.ABComplement.Preserves
#check @PhaseTwo.ABComplement.Preserves.mul
#print axioms PhaseTwo.ABComplement.Preserves.mul
#check @PhaseTwo.ABComplement.Preserves.of_mem
#print axioms PhaseTwo.ABComplement.Preserves.of_mem
#check @PhaseTwo.ABComplement.Preserves.commutator
#print axioms PhaseTwo.ABComplement.Preserves.commutator
#check @PhaseTwo.ABComplement.conjMap
#print axioms PhaseTwo.ABComplement.conjMap
#check @PhaseTwo.ABComplement.orbit
#print axioms PhaseTwo.ABComplement.orbit
#check @PhaseTwo.ABComplement.orbit_val
#print axioms PhaseTwo.ABComplement.orbit_val
#check @PhaseTwo.ABComplement.step
#print axioms PhaseTwo.ABComplement.step
#check @PhaseTwo.ABComplement.layer
#print axioms PhaseTwo.ABComplement.layer
#check @PhaseTwo.ABComplement.layer_zero
#print axioms PhaseTwo.ABComplement.layer_zero
#check @PhaseTwo.ABComplement.layer_succ
#print axioms PhaseTwo.ABComplement.layer_succ
#check @PhaseTwo.ABComplement.layer_le
#print axioms PhaseTwo.ABComplement.layer_le
#check @PhaseTwo.ABComplement.preserves_layer
#print axioms PhaseTwo.ABComplement.preserves_layer
#check @PhaseTwo.ABComplement.conjugacy
#print axioms PhaseTwo.ABComplement.conjugacy
#check @PhaseTwo.ABComplement.Limit
#print axioms PhaseTwo.ABComplement.Limit
#check @PhaseTwo.ABComplement.Limit.mul
#print axioms PhaseTwo.ABComplement.Limit.mul
#check @PhaseTwo.ABComplement.Limit.inv
#print axioms PhaseTwo.ABComplement.Limit.inv
#check @PhaseTwo.ABComplement.Limit.one
#print axioms PhaseTwo.ABComplement.Limit.one
#check @PhaseTwo.ABComplement.Limit.pow
#print axioms PhaseTwo.ABComplement.Limit.pow
#check @PhaseTwo.ABComplement.limit_one_iff
#print axioms PhaseTwo.ABComplement.limit_one_iff
#check @PhaseTwo.ABComplement.parabolic
#print axioms PhaseTwo.ABComplement.parabolic
#check @PhaseTwo.ABComplement.rising_le
#print axioms PhaseTwo.ABComplement.rising_le
#check @PhaseTwo.ABComplement.Limit.unique
#print axioms PhaseTwo.ABComplement.Limit.unique
#check @PhaseTwo.ABComplement.loop
#print axioms PhaseTwo.ABComplement.loop
#check @PhaseTwo.ABComplement.Fixed
#print axioms PhaseTwo.ABComplement.Fixed
#check @PhaseTwo.ABComplement.fixed_loop
#print axioms PhaseTwo.ABComplement.fixed_loop
#check @PhaseTwo.ABComplement.flow_loop
#print axioms PhaseTwo.ABComplement.flow_loop
#check @PhaseTwo.ABComplement.fixed_iff
#print axioms PhaseTwo.ABComplement.fixed_iff
#check @PhaseTwo.ABComplement.Fixed.limit
#print axioms PhaseTwo.ABComplement.Fixed.limit
#check @PhaseTwo.ABComplement.flow_add
#print axioms PhaseTwo.ABComplement.flow_add
#check @PhaseTwo.ABComplement.Limit.translate
#print axioms PhaseTwo.ABComplement.Limit.translate
#check @PhaseTwo.ABComplement.Limit.fixed
#print axioms PhaseTwo.ABComplement.Limit.fixed
#check @PhaseTwo.ABComplement.Limit.ratio
#print axioms PhaseTwo.ABComplement.Limit.ratio
#check @PhaseTwo.ABComplement.limit_iff
#print axioms PhaseTwo.ABComplement.limit_iff
#check @PhaseTwo.ABComplement.odd_root
#print axioms PhaseTwo.ABComplement.odd_root
#check @PhaseTwo.ABComplement.odd_test
#print axioms PhaseTwo.ABComplement.odd_test
#check @PhaseTwo.ABComplement.Active
#print axioms PhaseTwo.ABComplement.Active
#check @PhaseTwo.ABComplement.diagonal_value
#print axioms PhaseTwo.ABComplement.diagonal_value
#check @PhaseTwo.ABComplement.conjugate_eq_iff
#print axioms PhaseTwo.ABComplement.conjugate_eq_iff
#check @PhaseTwo.ABComplement.Active.trivial
#print axioms PhaseTwo.ABComplement.Active.trivial
#check @PhaseTwo.ABComplement.finite_detection
#print axioms PhaseTwo.ABComplement.finite_detection
#check @PhaseTwo.ABComplement.cyclic_test
#print axioms PhaseTwo.ABComplement.cyclic_test
#check @PhaseTwo.ABComplement.torus_test
#print axioms PhaseTwo.ABComplement.torus_test
#check @PhaseTwo.ABComplement.Complement
#print axioms PhaseTwo.ABComplement.Complement
#check @PhaseTwo.ABComplement.Complement.le
#print axioms PhaseTwo.ABComplement.Complement.le
#check @PhaseTwo.ABComplement.Complement.unique
#print axioms PhaseTwo.ABComplement.Complement.unique
#check @PhaseTwo.ABComplement.Complement.lift
#print axioms PhaseTwo.ABComplement.Complement.lift
#check @PhaseTwo.ABComplement.Complement.central
#print axioms PhaseTwo.ABComplement.Complement.central
#check @PhaseTwo.ABComplement.Complement.lift_pow
#print axioms PhaseTwo.ABComplement.Complement.lift_pow
#check @PhaseTwo.ABComplement.complement_iff
#print axioms PhaseTwo.ABComplement.complement_iff
#check @PhaseTwo.ABComplement.Transport
#print axioms PhaseTwo.ABComplement.Transport
#check @PhaseTwo.ABComplement.Limit.move
#print axioms PhaseTwo.ABComplement.Limit.move
#check @PhaseTwo.ABComplement.Transport.limit
#print axioms PhaseTwo.ABComplement.Transport.limit
#check @PhaseTwo.ABComplement.Transport.unique
#print axioms PhaseTwo.ABComplement.Transport.unique
#check @PhaseTwo.ABComplement.Complement.transport_of
#print axioms PhaseTwo.ABComplement.Complement.transport_of
#check @PhaseTwo.ABComplement.Complement.transport
#print axioms PhaseTwo.ABComplement.Complement.transport
#check @PhaseTwo.ABComplement.Transport.complement
#print axioms PhaseTwo.ABComplement.Transport.complement
#check @PhaseTwo.ABComplement.complement_of_fixed
#print axioms PhaseTwo.ABComplement.complement_of_fixed
#check @PhaseTwo.ABComplement.moved_test
#print axioms PhaseTwo.ABComplement.moved_test
#check @PhaseTwo.ABComplement.Complement.centralizer
#print axioms PhaseTwo.ABComplement.Complement.centralizer
#check @PhaseTwo.ABComplement.Complement.levi
#print axioms PhaseTwo.ABComplement.Complement.levi
#check @PhaseTwo.ABComplement.Fixed.neg
#print axioms PhaseTwo.ABComplement.Fixed.neg
#check @PhaseTwo.ABComplement.Limit.constant
#print axioms PhaseTwo.ABComplement.Limit.constant
#check @PhaseTwo.ABComplement.Limit.opposite
#print axioms PhaseTwo.ABComplement.Limit.opposite
#check @PhaseTwo.ABComplement.Fixed.compare
#print axioms PhaseTwo.ABComplement.Fixed.compare
#check @PhaseTwo.ABComplement.meet
#print axioms PhaseTwo.ABComplement.meet
#check @PhaseTwo.ABComplement.fixed_of_central
#print axioms PhaseTwo.ABComplement.fixed_of_central
#check @PhaseTwo.ABComplement.fixed_regular
#print axioms PhaseTwo.ABComplement.fixed_regular
#check @PhaseTwo.ABComplement.full_centralizer
#print axioms PhaseTwo.ABComplement.full_centralizer
#check @PhaseTwo.ABComplement.levi_iff_centralizer
#print axioms PhaseTwo.ABComplement.levi_iff_centralizer
#check @PhaseTwo.ABComplement.levi_iff_complement
#print axioms PhaseTwo.ABComplement.levi_iff_complement
#check @PhaseTwo.ABComplement.levi_iff_fixed
#print axioms PhaseTwo.ABComplement.levi_iff_fixed
#check @PhaseTwo.ABComplement.fixed_image
#print axioms PhaseTwo.ABComplement.fixed_image
#check @PhaseTwo.ABComplement.infinitesimal
#print axioms PhaseTwo.ABComplement.infinitesimal
#check @PhaseTwo.ABComplement.square_step
#print axioms PhaseTwo.ABComplement.square_step
#check @PhaseTwo.ABComplement.lift_order
#print axioms PhaseTwo.ABComplement.lift_order
#check @PhaseTwo.ABComplement.finite_test
#print axioms PhaseTwo.ABComplement.finite_test
#check @PhaseTwo.ABComplement.centralizer_iff
#print axioms PhaseTwo.ABComplement.centralizer_iff
#check @PhaseTwo.ABComplement.commute_all
#print axioms PhaseTwo.ABComplement.commute_all
#check @PhaseTwo.ABComplement.scheme_test
#print axioms PhaseTwo.ABComplement.scheme_test
#check @PhaseTwo.ABComplement.torus_split
#print axioms PhaseTwo.ABComplement.torus_split
#check @PhaseTwo.ABComplement.torus_scheme_test
#print axioms PhaseTwo.ABComplement.torus_scheme_test
#check @PhaseTwo.ABComplement.scheme_centralizer
#print axioms PhaseTwo.ABComplement.scheme_centralizer
#check @PhaseTwo.ABComplement.levi_iff_scheme_centralizer
#print axioms PhaseTwo.ABComplement.levi_iff_scheme_centralizer
#check @PhaseTwo.ABComplement.levi_iff_torus
#print axioms PhaseTwo.ABComplement.levi_iff_torus
#check @PhaseTwo.ABComplement.GroundFixed
#print axioms PhaseTwo.ABComplement.GroundFixed
#check @PhaseTwo.ABComplement.ground_iff
#print axioms PhaseTwo.ABComplement.ground_iff
#check @PhaseTwo.ABComplement.base_fixed
#print axioms PhaseTwo.ABComplement.base_fixed
#check @PhaseTwo.ABComplement.fixed_eval_iff
#print axioms PhaseTwo.ABComplement.fixed_eval_iff
#check @PhaseTwo.ABComplement.ground_torus
#print axioms PhaseTwo.ABComplement.ground_torus
#check @PhaseTwo.ABComplement.move_commutes
#print axioms PhaseTwo.ABComplement.move_commutes
#check @PhaseTwo.ABComplement.Transport.points
#print axioms PhaseTwo.ABComplement.Transport.points
#check @PhaseTwo.ABComplement.rayAt
#print axioms PhaseTwo.ABComplement.rayAt
#check @PhaseTwo.ABComplement.line
#print axioms PhaseTwo.ABComplement.line
#check @PhaseTwo.ABComplement.line_eval
#print axioms PhaseTwo.ABComplement.line_eval
#check @PhaseTwo.ABComplement.ray
#print axioms PhaseTwo.ABComplement.ray
#check @PhaseTwo.ABComplement.ray_eval
#print axioms PhaseTwo.ABComplement.ray_eval
#check @PhaseTwo.ABComplement.ray_eval_unit
#print axioms PhaseTwo.ABComplement.ray_eval_unit
#check @PhaseTwo.ABComplement.ray_ground
#print axioms PhaseTwo.ABComplement.ray_ground
#check @PhaseTwo.ABComplement.ray_natural
#print axioms PhaseTwo.ABComplement.ray_natural
#check @PhaseTwo.ABComplement.atValue
#print axioms PhaseTwo.ABComplement.atValue
#check @PhaseTwo.ABComplement.value_C
#print axioms PhaseTwo.ABComplement.value_C
#check @PhaseTwo.ABComplement.value_X
#print axioms PhaseTwo.ABComplement.value_X
#check @PhaseTwo.ABComplement.value_eval
#print axioms PhaseTwo.ABComplement.value_eval
#check @PhaseTwo.ABComplement.value_congr
#print axioms PhaseTwo.ABComplement.value_congr
#check @PhaseTwo.ABComplement.value_comp
#print axioms PhaseTwo.ABComplement.value_comp
#check @PhaseTwo.ABComplement.value_extend
#print axioms PhaseTwo.ABComplement.value_extend
#check @PhaseTwo.ABComplement.path_ext
#print axioms PhaseTwo.ABComplement.path_ext
#check @PhaseTwo.ABComplement.parameter
#print axioms PhaseTwo.ABComplement.parameter
#check @PhaseTwo.ABComplement.parameter_onto
#print axioms PhaseTwo.ABComplement.parameter_onto
#check @PhaseTwo.ABComplement.parameter_extend
#print axioms PhaseTwo.ABComplement.parameter_extend
#check @PhaseTwo.ABComplement.scale
#print axioms PhaseTwo.ABComplement.scale
#check @PhaseTwo.ABComplement.scale_extend
#print axioms PhaseTwo.ABComplement.scale_extend
#check @PhaseTwo.ABComplement.scale_ray
#print axioms PhaseTwo.ABComplement.scale_ray
#check @PhaseTwo.ABComplement.centralizes_scale
#print axioms PhaseTwo.ABComplement.centralizes_scale
#check @PhaseTwo.ABComplement.line_separating
#print axioms PhaseTwo.ABComplement.line_separating
#check @PhaseTwo.ABComplement.centralizes_iff_scale
#print axioms PhaseTwo.ABComplement.centralizes_iff_scale
#check @PhaseTwo.ABComplement.centralizes_ray
#print axioms PhaseTwo.ABComplement.centralizes_ray
#check @PhaseTwo.ABComplement.start
#print axioms PhaseTwo.ABComplement.start
#check @PhaseTwo.ABComplement.start_mul
#print axioms PhaseTwo.ABComplement.start_mul
#check @PhaseTwo.ABComplement.extend_start
#print axioms PhaseTwo.ABComplement.extend_start
#check @PhaseTwo.ABComplement.Path
#print axioms PhaseTwo.ABComplement.Path
#check @PhaseTwo.ABComplement.LimitOver
#print axioms PhaseTwo.ABComplement.LimitOver
#check @PhaseTwo.ABComplement.Path.value
#print axioms PhaseTwo.ABComplement.Path.value
#check @PhaseTwo.ABComplement.Path.zero
#print axioms PhaseTwo.ABComplement.Path.zero
#check @PhaseTwo.ABComplement.Path.unique
#print axioms PhaseTwo.ABComplement.Path.unique
#check @PhaseTwo.ABComplement.LimitOver.unique
#print axioms PhaseTwo.ABComplement.LimitOver.unique
#check @PhaseTwo.ABComplement.LimitOver.mul
#print axioms PhaseTwo.ABComplement.LimitOver.mul
#check @PhaseTwo.ABComplement.LimitOver.inv
#print axioms PhaseTwo.ABComplement.LimitOver.inv
#check @PhaseTwo.ABComplement.constant_limit
#print axioms PhaseTwo.ABComplement.constant_limit
#check @PhaseTwo.ABComplement.LimitOver.one
#print axioms PhaseTwo.ABComplement.LimitOver.one
#check @PhaseTwo.ABComplement.change
#print axioms PhaseTwo.ABComplement.change
#check @PhaseTwo.ABComplement.change_base
#print axioms PhaseTwo.ABComplement.change_base
#check @PhaseTwo.ABComplement.change_X
#print axioms PhaseTwo.ABComplement.change_X
#check @PhaseTwo.ABComplement.LimitOver.extend
#print axioms PhaseTwo.ABComplement.LimitOver.extend
#check @PhaseTwo.ABComplement.LimitOver.translate
#print axioms PhaseTwo.ABComplement.LimitOver.translate
#check @PhaseTwo.ABComplement.LimitOver.fixed
#print axioms PhaseTwo.ABComplement.LimitOver.fixed
#check @PhaseTwo.ABComplement.value_punctured
#print axioms PhaseTwo.ABComplement.value_punctured
#check @PhaseTwo.ABComplement.path_ground
#print axioms PhaseTwo.ABComplement.path_ground
#check @PhaseTwo.ABComplement.start_ray
#print axioms PhaseTwo.ABComplement.start_ray
#check @PhaseTwo.ABComplement.limit_ground
#print axioms PhaseTwo.ABComplement.limit_ground
#check @PhaseTwo.ABComplement.parabolicOver
#print axioms PhaseTwo.ABComplement.parabolicOver
#check @PhaseTwo.ABComplement.radical
#print axioms PhaseTwo.ABComplement.radical
#check @PhaseTwo.ABComplement.radical_le
#print axioms PhaseTwo.ABComplement.radical_le
#check @PhaseTwo.ABComplement.radical_extend
#print axioms PhaseTwo.ABComplement.radical_extend
#check @PhaseTwo.ABComplement.parabolic_extend
#print axioms PhaseTwo.ABComplement.parabolic_extend
#check @PhaseTwo.ABComplement.LimitOver.ratio
#print axioms PhaseTwo.ABComplement.LimitOver.ratio
#check @PhaseTwo.ABComplement.LimitOver.move
#print axioms PhaseTwo.ABComplement.LimitOver.move
#check @PhaseTwo.ABComplement.radical_normal
#print axioms PhaseTwo.ABComplement.radical_normal
#check @PhaseTwo.ABComplement.radical_ground
#print axioms PhaseTwo.ABComplement.radical_ground
#check @PhaseTwo.ABComplement.parabolic_ground
#print axioms PhaseTwo.ABComplement.parabolic_ground
#check @PhaseTwo.ABComplement.projection
#print axioms PhaseTwo.ABComplement.projection
#check @PhaseTwo.ABComplement.projection_spec
#print axioms PhaseTwo.ABComplement.projection_spec
#check @PhaseTwo.ABComplement.projection_fixed
#print axioms PhaseTwo.ABComplement.projection_fixed
#check @PhaseTwo.ABComplement.projection_kernel
#print axioms PhaseTwo.ABComplement.projection_kernel
#check @PhaseTwo.ABComplement.projection_natural
#print axioms PhaseTwo.ABComplement.projection_natural
#check @PhaseTwo.ABComplement.multiply
#print axioms PhaseTwo.ABComplement.multiply
#check @PhaseTwo.ABComplement.Factors
#print axioms PhaseTwo.ABComplement.Factors
#check @PhaseTwo.ABComplement.SchemeComplement
#print axioms PhaseTwo.ABComplement.SchemeComplement
#check @PhaseTwo.ABComplement.Factors.mono
#print axioms PhaseTwo.ABComplement.Factors.mono
#check @PhaseTwo.ABComplement.Factors.range
#print axioms PhaseTwo.ABComplement.Factors.range
#check @PhaseTwo.ABComplement.Factors.lift
#print axioms PhaseTwo.ABComplement.Factors.lift
#check @PhaseTwo.ABComplement.Factors.unique
#print axioms PhaseTwo.ABComplement.Factors.unique
#check @PhaseTwo.ABComplement.factors_iff
#print axioms PhaseTwo.ABComplement.factors_iff
#check @PhaseTwo.ABComplement.Factors.ground
#print axioms PhaseTwo.ABComplement.Factors.ground
#check @PhaseTwo.ABComplement.limit_of_moved
#print axioms PhaseTwo.ABComplement.limit_of_moved
#check @PhaseTwo.ABComplement.factors_of_moved
#print axioms PhaseTwo.ABComplement.factors_of_moved
#check @PhaseTwo.ABComplement.Complement.scheme
#print axioms PhaseTwo.ABComplement.Complement.scheme
#check @PhaseTwo.ABComplement.factors_iff_scheme
#print axioms PhaseTwo.ABComplement.factors_iff_scheme
#check @PhaseTwo.ABComplement.levi_iff_scheme_complement
#print axioms PhaseTwo.ABComplement.levi_iff_scheme_complement
#check @PhaseTwo.ABComplement.fixed_range
#print axioms PhaseTwo.ABComplement.fixed_range
#check @PhaseTwo.ABComplement.centralizes_move
#print axioms PhaseTwo.ABComplement.centralizes_move
#check @PhaseTwo.ABComplement.SchemeComplement.identify
#print axioms PhaseTwo.ABComplement.SchemeComplement.identify
#check @PhaseTwo.ABComplement.SchemeComplement.closed
#print axioms PhaseTwo.ABComplement.SchemeComplement.closed
#check @PhaseTwo.ABComplement.divisible
#print axioms PhaseTwo.ABComplement.divisible
#check @PhaseTwo.ABComplement.units_injective
#print axioms PhaseTwo.ABComplement.units_injective
#check @PhaseTwo.ABComplement.evaluates
#print axioms PhaseTwo.ABComplement.evaluates
#check @PhaseTwo.ABComplement.evaluates_onto
#print axioms PhaseTwo.ABComplement.evaluates_onto
#check @PhaseTwo.ABComplement.pull_onto
#print axioms PhaseTwo.ABComplement.pull_onto
#check @PhaseTwo.ABComplement.imageCharacters
#print axioms PhaseTwo.ABComplement.imageCharacters
#check @PhaseTwo.ABComplement.weight_in_image
#print axioms PhaseTwo.ABComplement.weight_in_image
#check @PhaseTwo.ABComplement.restricted_support
#print axioms PhaseTwo.ABComplement.restricted_support
#check @PhaseTwo.ABComplement.image_lattice
#print axioms PhaseTwo.ABComplement.image_lattice
#check @PhaseTwo.ABComplement.factor_support
#print axioms PhaseTwo.ABComplement.factor_support
#check @PhaseTwo.ABComplement.factor_torus
#print axioms PhaseTwo.ABComplement.factor_torus
#check @PhaseTwo.ABComplement.image_torus
#print axioms PhaseTwo.ABComplement.image_torus
#check @PhaseTwo.ABComplement.scale_regular
#print axioms PhaseTwo.ABComplement.scale_regular
#check @PhaseTwo.ABComplement.cocharacter_ext
#print axioms PhaseTwo.ABComplement.cocharacter_ext
#check @PhaseTwo.ABComplement.cocharacter
#print axioms PhaseTwo.ABComplement.cocharacter
#check @PhaseTwo.ABComplement.point_iff_scheme
#print axioms PhaseTwo.ABComplement.point_iff_scheme
#check @PhaseTwo.ABComplement.levi_iff_point_factorization
#print axioms PhaseTwo.ABComplement.levi_iff_point_factorization
#check @PhaseTwo.ABComplement.SchemeComplement.levi
#print axioms PhaseTwo.ABComplement.SchemeComplement.levi
#check @PhaseTwo.ABComplement.levi_iff_scheme
#print axioms PhaseTwo.ABComplement.levi_iff_scheme
#check @PhaseTwo.ABComplement.scalarAt
#print axioms PhaseTwo.ABComplement.scalarAt
#check @PhaseTwo.ABComplement.scalarAt_spec
#print axioms PhaseTwo.ABComplement.scalarAt_spec
#check @PhaseTwo.ABComplement.scalarLine
#print axioms PhaseTwo.ABComplement.scalarLine
#check @PhaseTwo.ABComplement.scalarLine_eval
#print axioms PhaseTwo.ABComplement.scalarLine_eval
#check @PhaseTwo.ABComplement.scalar
#print axioms PhaseTwo.ABComplement.scalar
#check @PhaseTwo.ABComplement.scale_scalar
#print axioms PhaseTwo.ABComplement.scale_scalar
#check @PhaseTwo.ABComplement.start_scalar
#print axioms PhaseTwo.ABComplement.start_scalar
#check @PhaseTwo.ABComplement.path_scalar
#print axioms PhaseTwo.ABComplement.path_scalar
#check @PhaseTwo.ABComplement.limit_scalar
#print axioms PhaseTwo.ABComplement.limit_scalar
#check @PhaseTwo.ABComplement.radical_scalar
#print axioms PhaseTwo.ABComplement.radical_scalar
#check @PhaseTwo.ABComplement.parabolic_scalar
#print axioms PhaseTwo.ABComplement.parabolic_scalar
#check @PhaseTwo.ABComplement.fixed_scalar
#print axioms PhaseTwo.ABComplement.fixed_scalar
#check @PhaseTwo.ABComplement.factors_scalar
#print axioms PhaseTwo.ABComplement.factors_scalar
#check @PhaseTwo.ABComplement.SchemeComplement.scalarExtension
#print axioms PhaseTwo.ABComplement.SchemeComplement.scalarExtension
#check @PhaseTwo.ABComplement.Geometric
#print axioms PhaseTwo.ABComplement.Geometric
#check @PhaseTwo.ABComplement.SchemeComplement.geometric
#print axioms PhaseTwo.ABComplement.SchemeComplement.geometric
#check @PhaseTwo.ABComplement.geometric_iff
#print axioms PhaseTwo.ABComplement.geometric_iff
#check @PhaseTwo.ABComplement.geometric_iff_points
#print axioms PhaseTwo.ABComplement.geometric_iff_points
#check @PhaseTwo.ABComplement.Geometric.levi
#print axioms PhaseTwo.ABComplement.Geometric.levi
#check @PhaseTwo.ABComplement.geometric_iff_torus
#print axioms PhaseTwo.ABComplement.geometric_iff_torus
#check @PhaseTwo.ABComplement.theoremA_levi
#print axioms PhaseTwo.ABComplement.theoremA_levi
#check @PhaseTwo.ABComplement.factorization
#print axioms PhaseTwo.ABComplement.factorization
#check @PhaseTwo.ABComplement.tate_factor
#print axioms PhaseTwo.ABComplement.tate_factor
#check @PhaseTwo.ABComplement.family
#print axioms PhaseTwo.ABComplement.family
#check @PhaseTwo.ABComplement.theoremB
#print axioms PhaseTwo.ABComplement.theoremB
#check @PhaseTwo.ABComplement.theoremB_degree
#print axioms PhaseTwo.ABComplement.theoremB_degree
