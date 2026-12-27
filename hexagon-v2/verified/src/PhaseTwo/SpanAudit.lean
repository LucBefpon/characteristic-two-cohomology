import PhaseTwo.SpanEven
import PhaseTwo.SpanBilateral
import PhaseTwo.SpanSquareKernel
import PhaseTwo.SpanInvolution
import PhaseTwo.SpanTorus
import PhaseTwo.SpanWhole
import PhaseTwo.SpanOrbit
import PhaseTwo.SpanGroupImage
import PhaseTwo.SpanLieLine
import PhaseTwo.SpanLieImage
import PhaseTwo.SpanVertex
import PhaseTwo.SpanSupport
import PhaseTwo.SpanLevi
import PhaseTwo.SpanMissing
import PhaseTwo.SpanDouble
import PhaseTwo.SpanLinked
import PhaseTwo.SpanBlock
import PhaseTwo.SpanInside
import PhaseTwo.SpanLong
import PhaseTwo.SpanJoint
import PhaseTwo.SpanPacket
import PhaseTwo.SpanSeparate
import PhaseTwo.SpanHeights
import PhaseTwo.SpanSides
import PhaseTwo.SpanDualLine
import PhaseTwo.SpanShear
import PhaseTwo.SpanSingle
import PhaseTwo.SpanNear
import PhaseTwo.SpanAdjoin
import PhaseTwo.SpanCoefficient
import PhaseTwo.SpanAnchor
import PhaseTwo.SpanProbeFamily
import PhaseTwo.SpanSamples
import PhaseTwo.SpanPure
import PhaseTwo.SpanBracket
import PhaseTwo.SpanNoncommuting
import PhaseTwo.SpanSparse
import PhaseTwo.SpanCentralBracket
import PhaseTwo.SpanMove
import PhaseTwo.SpanUp
import PhaseTwo.SpanLongString
import PhaseTwo.SpanQuadratic
import PhaseTwo.SpanPreserve
import PhaseTwo.SpanDenominator
import PhaseTwo.SpanRefinement
import PhaseTwo.SpanParity
import PhaseTwo.SpanOdd
import PhaseTwo.SpanNonflat
import PhaseTwo.SpanTotal
import PhaseTwo.SpanLongPeak
import PhaseTwo.SpanLongData
import PhaseTwo.SpanFlatNull
import PhaseTwo.SpanFrame
import PhaseTwo.SpanResolve
import PhaseTwo.SpanAlternating
import PhaseTwo.SpanNoFlip
import PhaseTwo.SpanAlternatingOrbit
import PhaseTwo.SpanTrace
import PhaseTwo.SpanLog
import PhaseTwo.SpanFlatLog
import PhaseTwo.SpanFlatRoot
import PhaseTwo.SpanReduce
import PhaseTwo.SpanGenerators
import PhaseTwo.SpanContain
import PhaseTwo.SpanOpposite
import PhaseTwo.SpanProjection
import PhaseTwo.SpanFourth
import PhaseTwo.SpanKernel
import PhaseTwo.SpanRooted
import PhaseTwo.SpanCocycle
import PhaseTwo.SpanAnnihilate
import PhaseTwo.SpanProduct
import PhaseTwo.SpanRecord
import PhaseTwo.SpanPair
import PhaseTwo.SpanBalance
import PhaseTwo.SpanAxes
import PhaseTwo.SpanAxisSpan
import PhaseTwo.SpanAxisParity
import PhaseTwo.SpanSet
import PhaseTwo.SpanAll

open PhaseTwo.Span

#check @PhaseTwo.Span.EvenWeight
#print axioms PhaseTwo.Span.EvenWeight
#check @PhaseTwo.Span.RightSquares
#print axioms PhaseTwo.Span.RightSquares
#check @PhaseTwo.Span.LeftSquares
#print axioms PhaseTwo.Span.LeftSquares
#check @PhaseTwo.Span.factor_ratio
#print axioms PhaseTwo.Span.factor_ratio
#check @PhaseTwo.Span.EvenWeight.right
#print axioms PhaseTwo.Span.EvenWeight.right
#check @PhaseTwo.Span.differential_transfer
#print axioms PhaseTwo.Span.differential_transfer
#check @PhaseTwo.Span.field_square
#print axioms PhaseTwo.Span.field_square
#check @PhaseTwo.Span.RightSquares.zero
#print axioms PhaseTwo.Span.RightSquares.zero
#check @PhaseTwo.Span.eig_product
#print axioms PhaseTwo.Span.eig_product
#check @PhaseTwo.Span.RightSquares.left
#print axioms PhaseTwo.Span.RightSquares.left
#check @PhaseTwo.Span.defect
#print axioms PhaseTwo.Span.defect
#check @PhaseTwo.Span.defect_expansion
#print axioms PhaseTwo.Span.defect_expansion
#check @PhaseTwo.Span.square_projection
#print axioms PhaseTwo.Span.square_projection
#check @PhaseTwo.Span.project_slice
#print axioms PhaseTwo.Span.project_slice
#check @PhaseTwo.Span.square_defect
#print axioms PhaseTwo.Span.square_defect
#check @PhaseTwo.Span.atIdentity
#print axioms PhaseTwo.Span.atIdentity
#check @PhaseTwo.Span.involutionTangent
#print axioms PhaseTwo.Span.involutionTangent
#check @PhaseTwo.Span.axes
#print axioms PhaseTwo.Span.axes
#check @PhaseTwo.Span.diagonal
#print axioms PhaseTwo.Span.diagonal
#check @PhaseTwo.Span.tangent_even
#print axioms PhaseTwo.Span.tangent_even
#check @PhaseTwo.Span.EvenWeight.annihilates
#print axioms PhaseTwo.Span.EvenWeight.annihilates
#check @PhaseTwo.Span.EvenWeight.torus
#print axioms PhaseTwo.Span.EvenWeight.torus
#check @PhaseTwo.Span.EvenWeight.undominated
#print axioms PhaseTwo.Span.EvenWeight.undominated
#check @PhaseTwo.Span.profile
#print axioms PhaseTwo.Span.profile
#check @PhaseTwo.Span.even_iff
#print axioms PhaseTwo.Span.even_iff
#check @PhaseTwo.Span.binary_factor
#print axioms PhaseTwo.Span.binary_factor
#check @PhaseTwo.Span.toral_expansion
#print axioms PhaseTwo.Span.toral_expansion
#check @PhaseTwo.Span.torus_span
#print axioms PhaseTwo.Span.torus_span
#check @PhaseTwo.Span.nullSpan
#print axioms PhaseTwo.Span.nullSpan
#check @PhaseTwo.Span.Stable
#print axioms PhaseTwo.Span.Stable
#check @PhaseTwo.Span.RootVectors
#print axioms PhaseTwo.Span.RootVectors
#check @PhaseTwo.Span.null_stable
#print axioms PhaseTwo.Span.null_stable
#check @PhaseTwo.Span.identity_stable
#print axioms PhaseTwo.Span.identity_stable
#check @PhaseTwo.Span.involution_stable
#print axioms PhaseTwo.Span.involution_stable
#check @PhaseTwo.Span.null_roots
#print axioms PhaseTwo.Span.null_roots
#check @PhaseTwo.Span.RootVectors.coroot
#print axioms PhaseTwo.Span.RootVectors.coroot
#check @PhaseTwo.Span.RootVectors.contains
#print axioms PhaseTwo.Span.RootVectors.contains
#check @PhaseTwo.Span.line_tangent
#print axioms PhaseTwo.Span.line_tangent
#check @PhaseTwo.Span.null_le
#print axioms PhaseTwo.Span.null_le
#check @PhaseTwo.Span.whole
#print axioms PhaseTwo.Span.whole
#check @PhaseTwo.Span.orbitSpan
#print axioms PhaseTwo.Span.orbitSpan
#check @PhaseTwo.Span.groupTangent
#print axioms PhaseTwo.Span.groupTangent
#check @PhaseTwo.Span.orbit_le
#print axioms PhaseTwo.Span.orbit_le
#check @PhaseTwo.Span.orbit_mem
#print axioms PhaseTwo.Span.orbit_mem
#check @PhaseTwo.Span.orbit_stable
#print axioms PhaseTwo.Span.orbit_stable
#check @PhaseTwo.Span.orbit_group_stable
#print axioms PhaseTwo.Span.orbit_group_stable
#check @PhaseTwo.Span.orbit_tangent_le
#print axioms PhaseTwo.Span.orbit_tangent_le
#check @PhaseTwo.Span.orbit_test
#print axioms PhaseTwo.Span.orbit_test
#check @PhaseTwo.Span.groupRestrict
#print axioms PhaseTwo.Span.groupRestrict
#check @PhaseTwo.Span.lieRestrict
#print axioms PhaseTwo.Span.lieRestrict
#check @PhaseTwo.Span.group_surj
#print axioms PhaseTwo.Span.group_surj
#check @PhaseTwo.Span.lie_surj
#print axioms PhaseTwo.Span.lie_surj
#check @PhaseTwo.Span.group_zero
#print axioms PhaseTwo.Span.group_zero
#check @PhaseTwo.Span.lie_zero
#print axioms PhaseTwo.Span.lie_zero
#check @PhaseTwo.Span.eq_zero_of_nonzero_eval
#print axioms PhaseTwo.Span.eq_zero_of_nonzero_eval
#check @PhaseTwo.Span.group_path_zero
#print axioms PhaseTwo.Span.group_path_zero
#check @PhaseTwo.Span.lower
#print axioms PhaseTwo.Span.lower
#check @PhaseTwo.Span.groupOne
#print axioms PhaseTwo.Span.groupOne
#check @PhaseTwo.Span.groupOne_apply
#print axioms PhaseTwo.Span.groupOne_apply
#check @PhaseTwo.Span.groupDifferential
#print axioms PhaseTwo.Span.groupDifferential
#check @PhaseTwo.Span.groupDifferential_inj
#print axioms PhaseTwo.Span.groupDifferential_inj
#check @PhaseTwo.Span.group_image
#print axioms PhaseTwo.Span.group_image
#check @PhaseTwo.Span.lieLine
#print axioms PhaseTwo.Span.lieLine
#check @PhaseTwo.Span.lieLine_eval
#print axioms PhaseTwo.Span.lieLine_eval
#check @PhaseTwo.Span.lieLine_linear
#print axioms PhaseTwo.Span.lieLine_linear
#check @PhaseTwo.Span.lieLine_zero
#print axioms PhaseTwo.Span.lieLine_zero
#check @PhaseTwo.Span.closure
#print axioms PhaseTwo.Span.closure
#check @PhaseTwo.Span.mem_closure
#print axioms PhaseTwo.Span.mem_closure
#check @PhaseTwo.Span.zero_closure
#print axioms PhaseTwo.Span.zero_closure
#check @PhaseTwo.Span.closure_span
#print axioms PhaseTwo.Span.closure_span
#check @PhaseTwo.Span.lieOrigin
#print axioms PhaseTwo.Span.lieOrigin
#check @PhaseTwo.Span.lieOrigin_apply
#print axioms PhaseTwo.Span.lieOrigin_apply
#check @PhaseTwo.Span.lieRay
#print axioms PhaseTwo.Span.lieRay
#check @PhaseTwo.Span.lieRay_apply
#print axioms PhaseTwo.Span.lieRay_apply
#check @PhaseTwo.Span.lieRay_const
#print axioms PhaseTwo.Span.lieRay_const
#check @PhaseTwo.Span.first_mul
#print axioms PhaseTwo.Span.first_mul
#check @PhaseTwo.Span.lieVelocity
#print axioms PhaseTwo.Span.lieVelocity
#check @PhaseTwo.Span.lieDifferential
#print axioms PhaseTwo.Span.lieDifferential
#check @PhaseTwo.Span.lieDifferential_apply
#print axioms PhaseTwo.Span.lieDifferential_apply
#check @PhaseTwo.Span.lieDifferential_inj
#print axioms PhaseTwo.Span.lieDifferential_inj
#check @PhaseTwo.Span.lie_image
#print axioms PhaseTwo.Span.lie_image
#check @PhaseTwo.Span.group_lower
#print axioms PhaseTwo.Span.group_lower
#check @PhaseTwo.Span.if_all_roots
#print axioms PhaseTwo.Span.if_all_roots
#check @PhaseTwo.Span.closure_affine_span
#print axioms PhaseTwo.Span.closure_affine_span
#check @PhaseTwo.Span.Bound
#print axioms PhaseTwo.Span.Bound
#check @PhaseTwo.Span.Vertex
#print axioms PhaseTwo.Span.Vertex
#check @PhaseTwo.Span.vertex_of_bound
#print axioms PhaseTwo.Span.vertex_of_bound
#check @PhaseTwo.Span.vertex_of_roots
#print axioms PhaseTwo.Span.vertex_of_roots
#check @PhaseTwo.Span.Vertex.equiv
#print axioms PhaseTwo.Span.Vertex.equiv
#check @PhaseTwo.Span.Active
#print axioms PhaseTwo.Span.Active
#check @PhaseTwo.Span.Supported
#print axioms PhaseTwo.Span.Supported
#check @PhaseTwo.Span.Active.move
#print axioms PhaseTwo.Span.Active.move
#check @PhaseTwo.Span.Active.neg_iff
#print axioms PhaseTwo.Span.Active.neg_iff
#check @PhaseTwo.Span.Active.mem
#print axioms PhaseTwo.Span.Active.mem
#check @PhaseTwo.Span.Active.coroot
#print axioms PhaseTwo.Span.Active.coroot
#check @PhaseTwo.Span.Cuts
#print axioms PhaseTwo.Span.Cuts
#check @PhaseTwo.Span.exists_cut
#print axioms PhaseTwo.Span.exists_cut
#check @PhaseTwo.Span.Cuts.fixed
#print axioms PhaseTwo.Span.Cuts.fixed
#check @PhaseTwo.Span.Cuts.central_exp
#print axioms PhaseTwo.Span.Cuts.central_exp
#check @PhaseTwo.Span.lift_of_subgroup
#print axioms PhaseTwo.Span.lift_of_subgroup
#check @PhaseTwo.Span.Cuts.lift
#print axioms PhaseTwo.Span.Cuts.lift
#check @PhaseTwo.Span.support_bound
#print axioms PhaseTwo.Span.support_bound
#check @PhaseTwo.Span.Stable.term_one
#print axioms PhaseTwo.Span.Stable.term_one
#check @PhaseTwo.Span.Stable.missing
#print axioms PhaseTwo.Span.Stable.missing
#check @PhaseTwo.Span.missing_even
#print axioms PhaseTwo.Span.missing_even
#check @PhaseTwo.Span.bound_of_support
#print axioms PhaseTwo.Span.bound_of_support
#check @PhaseTwo.Span.Mixed
#print axioms PhaseTwo.Span.Mixed
#check @PhaseTwo.Span.mixed_bound
#print axioms PhaseTwo.Span.mixed_bound
#check @PhaseTwo.Span.double_pair
#print axioms PhaseTwo.Span.double_pair
#check @PhaseTwo.Span.double_metric
#print axioms PhaseTwo.Span.double_metric
#check @PhaseTwo.Span.vertex_of_no_double_edge
#print axioms PhaseTwo.Span.vertex_of_no_double_edge
#check @PhaseTwo.Span.vertex_simply_laced
#print axioms PhaseTwo.Span.vertex_simply_laced
#check @PhaseTwo.Span.Moved
#print axioms PhaseTwo.Span.Moved
#check @PhaseTwo.Span.Moved.trans
#print axioms PhaseTwo.Span.Moved.trans
#check @PhaseTwo.Span.Moved.refl
#print axioms PhaseTwo.Span.Moved.refl
#check @PhaseTwo.Span.moved_reflect
#print axioms PhaseTwo.Span.moved_reflect
#check @PhaseTwo.Span.moved_neg
#print axioms PhaseTwo.Span.moved_neg
#check @PhaseTwo.Span.Moved.symm
#print axioms PhaseTwo.Span.Moved.symm
#check @PhaseTwo.Span.Moved.active
#print axioms PhaseTwo.Span.Moved.active
#check @PhaseTwo.Span.Moved.metric
#print axioms PhaseTwo.Span.Moved.metric
#check @PhaseTwo.Span.linked_touch
#print axioms PhaseTwo.Span.linked_touch
#check @PhaseTwo.Span.linked_move
#print axioms PhaseTwo.Span.linked_move
#check @PhaseTwo.Span.Block
#print axioms PhaseTwo.Span.Block
#check @PhaseTwo.Span.Block.inside
#print axioms PhaseTwo.Span.Block.inside
#check @PhaseTwo.Span.Block.short
#print axioms PhaseTwo.Span.Block.short
#check @PhaseTwo.Span.Block.long
#print axioms PhaseTwo.Span.Block.long
#check @PhaseTwo.Span.Block.signed
#print axioms PhaseTwo.Span.Block.signed
#check @PhaseTwo.Span.Block.neg
#print axioms PhaseTwo.Span.Block.neg
#check @PhaseTwo.Span.Block.neg_active
#print axioms PhaseTwo.Span.Block.neg_active
#check @PhaseTwo.Span.Block.short_neg
#print axioms PhaseTwo.Span.Block.short_neg
#check @PhaseTwo.Span.Block.long_neg
#print axioms PhaseTwo.Span.Block.long_neg
#check @PhaseTwo.Span.Block.z_long
#print axioms PhaseTwo.Span.Block.z_long
#check @PhaseTwo.Span.Block.rank
#print axioms PhaseTwo.Span.Block.rank
#check @PhaseTwo.Span.Block.sign
#print axioms PhaseTwo.Span.Block.sign
#check @PhaseTwo.Span.Block.witness
#print axioms PhaseTwo.Span.Block.witness
#check @PhaseTwo.Span.Block.positive_short
#print axioms PhaseTwo.Span.Block.positive_short
#check @PhaseTwo.Span.Block.positive_long
#print axioms PhaseTwo.Span.Block.positive_long
#check @PhaseTwo.Span.Block.short_norm
#print axioms PhaseTwo.Span.Block.short_norm
#check @PhaseTwo.Span.Block.long_norm
#print axioms PhaseTwo.Span.Block.long_norm
#check @PhaseTwo.Span.Block.same_norm
#print axioms PhaseTwo.Span.Block.same_norm
#check @PhaseTwo.Span.Block.moved_positive
#print axioms PhaseTwo.Span.Block.moved_positive
#check @PhaseTwo.Span.Block.moved
#print axioms PhaseTwo.Span.Block.moved
#check @PhaseTwo.Span.Block.short_move
#print axioms PhaseTwo.Span.Block.short_move
#check @PhaseTwo.Span.Block.long_move
#print axioms PhaseTwo.Span.Block.long_move
#check @PhaseTwo.Span.Block.outside
#print axioms PhaseTwo.Span.Block.outside
#check @PhaseTwo.Span.Block.member
#print axioms PhaseTwo.Span.Block.member
#check @PhaseTwo.Span.Block.inside_span
#print axioms PhaseTwo.Span.Block.inside_span
#check @PhaseTwo.Span.Block.span_inside
#print axioms PhaseTwo.Span.Block.span_inside
#check @PhaseTwo.Span.Block.reflect
#print axioms PhaseTwo.Span.Block.reflect
#check @PhaseTwo.Span.Block.reflected
#print axioms PhaseTwo.Span.Block.reflected
#check @PhaseTwo.Span.Block.reflect_short
#print axioms PhaseTwo.Span.Block.reflect_short
#check @PhaseTwo.Span.Block.reflect_long
#print axioms PhaseTwo.Span.Block.reflect_long
#check @PhaseTwo.Span.Block.short_of_norm
#print axioms PhaseTwo.Span.Block.short_of_norm
#check @PhaseTwo.Span.Block.long_of_norm
#print axioms PhaseTwo.Span.Block.long_of_norm
#check @PhaseTwo.Span.Block.mixed_pair
#print axioms PhaseTwo.Span.Block.mixed_pair
#check @PhaseTwo.Span.Block.long_short
#print axioms PhaseTwo.Span.Block.long_short
#check @PhaseTwo.Span.Block.signed_touch
#print axioms PhaseTwo.Span.Block.signed_touch
#check @PhaseTwo.Span.Block.flat
#print axioms PhaseTwo.Span.Block.flat
#check @PhaseTwo.Span.same_pair
#print axioms PhaseTwo.Span.same_pair
#check @PhaseTwo.Span.same_pair_le
#print axioms PhaseTwo.Span.same_pair_le
#check @PhaseTwo.Span.weyl_metric
#print axioms PhaseTwo.Span.weyl_metric
#check @PhaseTwo.Span.Block.long_weyl
#print axioms PhaseTwo.Span.Block.long_weyl
#check @PhaseTwo.Span.Block.short_weyl
#print axioms PhaseTwo.Span.Block.short_weyl
#check @PhaseTwo.Span.Block.neighbor
#print axioms PhaseTwo.Span.Block.neighbor
#check @PhaseTwo.Span.Block.reflection_link
#print axioms PhaseTwo.Span.Block.reflection_link
#check @PhaseTwo.Span.Block.long_step
#print axioms PhaseTwo.Span.Block.long_step
#check @PhaseTwo.Span.Block.touches_long
#print axioms PhaseTwo.Span.Block.touches_long
#check @PhaseTwo.Span.Block.a_long_step
#print axioms PhaseTwo.Span.Block.a_long_step
#check @PhaseTwo.Span.Block.joint
#print axioms PhaseTwo.Span.Block.joint
#check @PhaseTwo.Span.Block.positive_touch
#print axioms PhaseTwo.Span.Block.positive_touch
#check @PhaseTwo.Span.Block.joint_signed
#print axioms PhaseTwo.Span.Block.joint_signed
#check @PhaseTwo.Span.Block.orthogonal_sum
#print axioms PhaseTwo.Span.Block.orthogonal_sum
#check @PhaseTwo.Span.Packet
#print axioms PhaseTwo.Span.Packet
#check @PhaseTwo.Span.packet
#print axioms PhaseTwo.Span.packet
#check @PhaseTwo.Span.Packet.sum_mem
#print axioms PhaseTwo.Span.Packet.sum_mem
#check @PhaseTwo.Span.Packet.active
#print axioms PhaseTwo.Span.Packet.active
#check @PhaseTwo.Span.Packet.unique
#print axioms PhaseTwo.Span.Packet.unique
#check @PhaseTwo.Span.Block.no_mix
#print axioms PhaseTwo.Span.Block.no_mix
#check @PhaseTwo.Span.Block.commutes
#print axioms PhaseTwo.Span.Block.commutes
#check @PhaseTwo.Span.Block.fixed
#print axioms PhaseTwo.Span.Block.fixed
#check @PhaseTwo.Span.exteriorFixed
#print axioms PhaseTwo.Span.exteriorFixed
#check @PhaseTwo.Span.Block.core
#print axioms PhaseTwo.Span.Block.core
#check @PhaseTwo.Span.Block.core_torus
#print axioms PhaseTwo.Span.Block.core_torus
#check @PhaseTwo.Span.Block.core_root
#print axioms PhaseTwo.Span.Block.core_root
#check @PhaseTwo.Span.Block.core_stable
#print axioms PhaseTwo.Span.Block.core_stable
#check @PhaseTwo.Span.Block.core_short
#print axioms PhaseTwo.Span.Block.core_short
#check @PhaseTwo.Span.Block.core_support
#print axioms PhaseTwo.Span.Block.core_support
#check @PhaseTwo.Span.Stable.term
#print axioms PhaseTwo.Span.Stable.term
#check @PhaseTwo.Span.Peak
#print axioms PhaseTwo.Span.Peak
#check @PhaseTwo.Span.peak
#print axioms PhaseTwo.Span.peak
#check @PhaseTwo.Span.Peak.heights
#print axioms PhaseTwo.Span.Peak.heights
#check @PhaseTwo.Span.Peak.fixed
#print axioms PhaseTwo.Span.Peak.fixed
#check @PhaseTwo.Span.Peak.proj
#print axioms PhaseTwo.Span.Peak.proj
#check @PhaseTwo.Span.triDirections
#print axioms PhaseTwo.Span.triDirections
#check @PhaseTwo.Span.triangular_dense
#print axioms PhaseTwo.Span.triangular_dense
#check @PhaseTwo.Span.Block.side
#print axioms PhaseTwo.Span.Block.side
#check @PhaseTwo.Span.Peak.dense
#print axioms PhaseTwo.Span.Peak.dense
#check @PhaseTwo.Span.LineData
#print axioms PhaseTwo.Span.LineData
#check @PhaseTwo.Span.line_data
#print axioms PhaseTwo.Span.line_data
#check @PhaseTwo.Span.LineData.e
#print axioms PhaseTwo.Span.LineData.e
#check @PhaseTwo.Span.LineData.f
#print axioms PhaseTwo.Span.LineData.f
#check @PhaseTwo.Span.LineData.φ
#print axioms PhaseTwo.Span.LineData.φ
#check @PhaseTwo.Span.LineData.e_weight
#print axioms PhaseTwo.Span.LineData.e_weight
#check @PhaseTwo.Span.LineData.f_weight
#print axioms PhaseTwo.Span.LineData.f_weight
#check @PhaseTwo.Span.LineData.e_core
#print axioms PhaseTwo.Span.LineData.e_core
#check @PhaseTwo.Span.LineData.f_core
#print axioms PhaseTwo.Span.LineData.f_core
#check @PhaseTwo.Span.LineData.flip
#print axioms PhaseTwo.Span.LineData.flip
#check @PhaseTwo.Span.LineData.proj
#print axioms PhaseTwo.Span.LineData.proj
#check @PhaseTwo.Span.LineData.φ_f
#print axioms PhaseTwo.Span.LineData.φ_f
#check @PhaseTwo.Span.LineData.φ_e
#print axioms PhaseTwo.Span.LineData.φ_e
#check @PhaseTwo.Span.LineData.cell
#print axioms PhaseTwo.Span.LineData.cell
#check @PhaseTwo.Span.LineData.symm
#print axioms PhaseTwo.Span.LineData.symm
#check @PhaseTwo.Span.LineData.weight_bound
#print axioms PhaseTwo.Span.LineData.weight_bound
#check @PhaseTwo.Span.LineData.two
#print axioms PhaseTwo.Span.LineData.two
#check @PhaseTwo.Span.LineData.rank_one
#print axioms PhaseTwo.Span.LineData.rank_one
#check @PhaseTwo.Span.LineData.shear_weight
#print axioms PhaseTwo.Span.LineData.shear_weight
#check @PhaseTwo.Span.LineData.shear
#print axioms PhaseTwo.Span.LineData.shear
#check @PhaseTwo.Span.Moved.parameter
#print axioms PhaseTwo.Span.Moved.parameter
#check @PhaseTwo.Span.Away
#print axioms PhaseTwo.Span.Away
#check @PhaseTwo.Span.Single
#print axioms PhaseTwo.Span.Single
#check @PhaseTwo.Span.Single.of_mem
#print axioms PhaseTwo.Span.Single.of_mem
#check @PhaseTwo.Span.Single.conj
#print axioms PhaseTwo.Span.Single.conj
#check @PhaseTwo.Span.Single.mul
#print axioms PhaseTwo.Span.Single.mul
#check @PhaseTwo.Span.LineData.single
#print axioms PhaseTwo.Span.LineData.single
#check @PhaseTwo.Span.Packet.liftRoot
#print axioms PhaseTwo.Span.Packet.liftRoot
#check @PhaseTwo.Span.Packet.single_list
#print axioms PhaseTwo.Span.Packet.single_list
#check @PhaseTwo.Span.Packet.single
#print axioms PhaseTwo.Span.Packet.single
#check @PhaseTwo.Span.QuadraticData
#print axioms PhaseTwo.Span.QuadraticData
#check @PhaseTwo.Span.QuadraticData.approximate
#print axioms PhaseTwo.Span.QuadraticData.approximate
#check @PhaseTwo.Span.Generates
#print axioms PhaseTwo.Span.Generates
#check @PhaseTwo.Span.QuadraticData.approx
#print axioms PhaseTwo.Span.QuadraticData.approx
#check @PhaseTwo.Span.Generates.squares
#print axioms PhaseTwo.Span.Generates.squares
#check @PhaseTwo.Span.push_mem
#print axioms PhaseTwo.Span.push_mem
#check @PhaseTwo.Span.QuadraticData.near
#print axioms PhaseTwo.Span.QuadraticData.near
#check @PhaseTwo.Span.adjoin_finite
#print axioms PhaseTwo.Span.adjoin_finite
#check @PhaseTwo.Span.generates_adjoin
#print axioms PhaseTwo.Span.generates_adjoin
#check @PhaseTwo.Span.QuadraticData.local
#print axioms PhaseTwo.Span.QuadraticData.local
#check @PhaseTwo.Span.finite_coords
#print axioms PhaseTwo.Span.finite_coords
#check @PhaseTwo.Span.matrix
#print axioms PhaseTwo.Span.matrix
#check @PhaseTwo.Span.matrix_eval
#print axioms PhaseTwo.Span.matrix_eval
#check @PhaseTwo.Span.matrix_zero
#print axioms PhaseTwo.Span.matrix_zero
#check @PhaseTwo.Span.vanish_scalar
#print axioms PhaseTwo.Span.vanish_scalar
#check @PhaseTwo.Span.matrix_root
#print axioms PhaseTwo.Span.matrix_root
#check @PhaseTwo.Span.matrix_toral
#print axioms PhaseTwo.Span.matrix_toral
#check @PhaseTwo.Span.Tests
#print axioms PhaseTwo.Span.Tests
#check @PhaseTwo.Span.point
#print axioms PhaseTwo.Span.point
#check @PhaseTwo.Span.ρ
#print axioms PhaseTwo.Span.ρ
#check @PhaseTwo.Span.vertexEval
#print axioms PhaseTwo.Span.vertexEval
#check @PhaseTwo.Span.ρ_apply
#print axioms PhaseTwo.Span.ρ_apply
#check @PhaseTwo.Span.ρ_none
#print axioms PhaseTwo.Span.ρ_none
#check @PhaseTwo.Span.ρ_vertex
#print axioms PhaseTwo.Span.ρ_vertex
#check @PhaseTwo.Span.ρ_tangent
#print axioms PhaseTwo.Span.ρ_tangent
#check @PhaseTwo.Span.jet_product
#print axioms PhaseTwo.Span.jet_product
#check @PhaseTwo.Span.jet_local
#print axioms PhaseTwo.Span.jet_local
#check @PhaseTwo.Span.LineData.U
#print axioms PhaseTwo.Span.LineData.U
#check @PhaseTwo.Span.LineData.L
#print axioms PhaseTwo.Span.LineData.L
#check @PhaseTwo.Span.LineData.U_mem
#print axioms PhaseTwo.Span.LineData.U_mem
#check @PhaseTwo.Span.LineData.symmetric
#print axioms PhaseTwo.Span.LineData.symmetric
#check @PhaseTwo.Span.LineData.φ_ad
#print axioms PhaseTwo.Span.LineData.φ_ad
#check @PhaseTwo.Span.LineData.L_ad
#print axioms PhaseTwo.Span.LineData.L_ad
#check @PhaseTwo.Span.LineData.diagonal
#print axioms PhaseTwo.Span.LineData.diagonal
#check @PhaseTwo.Span.LineData.origin
#print axioms PhaseTwo.Span.LineData.origin
#check @PhaseTwo.Span.LineData.translate
#print axioms PhaseTwo.Span.LineData.translate
#check @PhaseTwo.Span.Block.quiet
#print axioms PhaseTwo.Span.Block.quiet
#check @PhaseTwo.Span.Block.away
#print axioms PhaseTwo.Span.Block.away
#check @PhaseTwo.Span.Samples
#print axioms PhaseTwo.Span.Samples
#check @PhaseTwo.Span.samples
#print axioms PhaseTwo.Span.samples
#check @PhaseTwo.Span.Samples.X
#print axioms PhaseTwo.Span.Samples.X
#check @PhaseTwo.Span.Samples.z
#print axioms PhaseTwo.Span.Samples.z
#check @PhaseTwo.Span.Samples.mem_core
#print axioms PhaseTwo.Span.Samples.mem_core
#check @PhaseTwo.Span.Samples.zero_z
#print axioms PhaseTwo.Span.Samples.zero_z
#check @PhaseTwo.Span.Samples.expansion
#print axioms PhaseTwo.Span.Samples.expansion
#check @PhaseTwo.Span.Samples.matrix_eq
#print axioms PhaseTwo.Span.Samples.matrix_eq
#check @PhaseTwo.Span.Samples.square
#print axioms PhaseTwo.Span.Samples.square
#check @PhaseTwo.Span.Detect
#print axioms PhaseTwo.Span.Detect
#check @PhaseTwo.Span.Samples.quadratic
#print axioms PhaseTwo.Span.Samples.quadratic
#check @PhaseTwo.Span.Samples.regular
#print axioms PhaseTwo.Span.Samples.regular
#check @PhaseTwo.Span.Samples.vanishes
#print axioms PhaseTwo.Span.Samples.vanishes
#check @PhaseTwo.Span.Samples.detect_vanishes
#print axioms PhaseTwo.Span.Samples.detect_vanishes
#check @PhaseTwo.Span.Pure
#print axioms PhaseTwo.Span.Pure
#check @PhaseTwo.Span.LineData.input
#print axioms PhaseTwo.Span.LineData.input
#check @PhaseTwo.Span.LineData.output
#print axioms PhaseTwo.Span.LineData.output
#check @PhaseTwo.Span.LineData.φ_proj
#print axioms PhaseTwo.Span.LineData.φ_proj
#check @PhaseTwo.Span.LineData.detect_of_bracket
#print axioms PhaseTwo.Span.LineData.detect_of_bracket
#check @PhaseTwo.Span.LineData.off
#print axioms PhaseTwo.Span.LineData.off
#check @PhaseTwo.Span.Block.no_increase
#print axioms PhaseTwo.Span.Block.no_increase
#check @PhaseTwo.Span.Block.bracket_zero
#print axioms PhaseTwo.Span.Block.bracket_zero
#check @PhaseTwo.Span.coroot_test
#print axioms PhaseTwo.Span.coroot_test
#check @PhaseTwo.Span.Block.minus_bracket
#print axioms PhaseTwo.Span.Block.minus_bracket
#check @PhaseTwo.Span.Block.plus_bracket
#print axioms PhaseTwo.Span.Block.plus_bracket
#check @PhaseTwo.Span.Block.sparse
#print axioms PhaseTwo.Span.Block.sparse
#check @PhaseTwo.Span.Block.nonsparse
#print axioms PhaseTwo.Span.Block.nonsparse
#check @PhaseTwo.Span.LineData.detect
#print axioms PhaseTwo.Span.LineData.detect
#check @PhaseTwo.Span.Block.touching
#print axioms PhaseTwo.Span.Block.touching
#check @PhaseTwo.Span.Block.adjacent
#print axioms PhaseTwo.Span.Block.adjacent
#check @PhaseTwo.Span.Samples.no_long
#print axioms PhaseTwo.Span.Samples.no_long
#check @PhaseTwo.Span.Packet.nonsparse
#print axioms PhaseTwo.Span.Packet.nonsparse
#check @PhaseTwo.Span.torus_shift
#print axioms PhaseTwo.Span.torus_shift
#check @PhaseTwo.Span.torus_fixed
#print axioms PhaseTwo.Span.torus_fixed
#check @PhaseTwo.Span.Block.short_pair
#print axioms PhaseTwo.Span.Block.short_pair
#check @PhaseTwo.Span.LineData.h
#print axioms PhaseTwo.Span.LineData.h
#check @PhaseTwo.Span.LineData.h_mem
#print axioms PhaseTwo.Span.LineData.h_mem
#check @PhaseTwo.Span.LineData.h_fixed
#print axioms PhaseTwo.Span.LineData.h_fixed
#check @PhaseTwo.Span.LineData.bracket
#print axioms PhaseTwo.Span.LineData.bracket
#check @PhaseTwo.Span.LineData.η
#print axioms PhaseTwo.Span.LineData.η
#check @PhaseTwo.Span.LineData.bracket_weight
#print axioms PhaseTwo.Span.LineData.bracket_weight
#check @PhaseTwo.Span.LineData.bracket_core
#print axioms PhaseTwo.Span.LineData.bracket_core
#check @PhaseTwo.Span.LineData.bracket_U
#print axioms PhaseTwo.Span.LineData.bracket_U
#check @PhaseTwo.Span.LineData.commutator
#print axioms PhaseTwo.Span.LineData.commutator
#check @PhaseTwo.Span.LineData.pure_shear
#print axioms PhaseTwo.Span.LineData.pure_shear
#check @PhaseTwo.Span.transport_proj
#print axioms PhaseTwo.Span.transport_proj
#check @PhaseTwo.Span.transport_weight
#print axioms PhaseTwo.Span.transport_weight
#check @PhaseTwo.Span.Moved.normalized
#print axioms PhaseTwo.Span.Moved.normalized
#check @PhaseTwo.Span.Axis
#print axioms PhaseTwo.Span.Axis
#check @PhaseTwo.Span.LineData.axis
#print axioms PhaseTwo.Span.LineData.axis
#check @PhaseTwo.Span.up
#print axioms PhaseTwo.Span.up
#check @PhaseTwo.Span.up_pos
#print axioms PhaseTwo.Span.up_pos
#check @PhaseTwo.Span.up_not
#print axioms PhaseTwo.Span.up_not
#check @PhaseTwo.Span.up_torus
#print axioms PhaseTwo.Span.up_torus
#check @PhaseTwo.Span.up_weight
#print axioms PhaseTwo.Span.up_weight
#check @PhaseTwo.Span.up_other
#print axioms PhaseTwo.Span.up_other
#check @PhaseTwo.Span.up_mem
#print axioms PhaseTwo.Span.up_mem
#check @PhaseTwo.Span.LineData.span_shear
#print axioms PhaseTwo.Span.LineData.span_shear
#check @PhaseTwo.Span.LineData.up_h
#print axioms PhaseTwo.Span.LineData.up_h
#check @PhaseTwo.Span.LineData.L_h
#print axioms PhaseTwo.Span.LineData.L_h
#check @PhaseTwo.Span.LineData.Q
#print axioms PhaseTwo.Span.LineData.Q
#check @PhaseTwo.Span.LineData.Q_one
#print axioms PhaseTwo.Span.LineData.Q_one
#check @PhaseTwo.Span.LineData.Q_torus
#print axioms PhaseTwo.Span.LineData.Q_torus
#check @PhaseTwo.Span.Block.long_string
#print axioms PhaseTwo.Span.Block.long_string
#check @PhaseTwo.Span.Block.long_action
#print axioms PhaseTwo.Span.Block.long_action
#check @PhaseTwo.Span.Block.long_step_weight
#print axioms PhaseTwo.Span.Block.long_step_weight
#check @PhaseTwo.Span.SimpleSign
#print axioms PhaseTwo.Span.SimpleSign
#check @PhaseTwo.Span.Block.long_simple
#print axioms PhaseTwo.Span.Block.long_simple
#check @PhaseTwo.Span.Block.long_simple_neg
#print axioms PhaseTwo.Span.Block.long_simple_neg
#check @PhaseTwo.Span.LineData.u
#print axioms PhaseTwo.Span.LineData.u
#check @PhaseTwo.Span.LineData.u_inv
#print axioms PhaseTwo.Span.LineData.u_inv
#check @PhaseTwo.Span.LineData.L_mul
#print axioms PhaseTwo.Span.LineData.L_mul
#check @PhaseTwo.Span.LineData.U_mul
#print axioms PhaseTwo.Span.LineData.U_mul
#check @PhaseTwo.Span.LineData.u_U
#print axioms PhaseTwo.Span.LineData.u_U
#check @PhaseTwo.Span.LineData.Q_short
#print axioms PhaseTwo.Span.LineData.Q_short
#check @PhaseTwo.Span.Block.fixed_long_torus
#print axioms PhaseTwo.Span.Block.fixed_long_torus
#check @PhaseTwo.Span.Block.long_preserves_weight
#print axioms PhaseTwo.Span.Block.long_preserves_weight
#check @PhaseTwo.Span.Block.passive
#print axioms PhaseTwo.Span.Block.passive
#check @PhaseTwo.Span.LineData.Q_passive
#print axioms PhaseTwo.Span.LineData.Q_passive
#check @PhaseTwo.Span.Samples.shift
#print axioms PhaseTwo.Span.Samples.shift
#check @PhaseTwo.Span.Samples.products
#print axioms PhaseTwo.Span.Samples.products
#check @PhaseTwo.Span.Samples.piece
#print axioms PhaseTwo.Span.Samples.piece
#check @PhaseTwo.Span.Samples.regular_Q
#print axioms PhaseTwo.Span.Samples.regular_Q
#check @PhaseTwo.Span.Samples.reads
#print axioms PhaseTwo.Span.Samples.reads
#check @PhaseTwo.Span.Samples.vanishes_of_reads
#print axioms PhaseTwo.Span.Samples.vanishes_of_reads
#check @PhaseTwo.Span.Refines
#print axioms PhaseTwo.Span.Refines
#check @PhaseTwo.Span.Refines.square
#print axioms PhaseTwo.Span.Refines.square
#check @PhaseTwo.Span.zero_torus
#print axioms PhaseTwo.Span.zero_torus
#check @PhaseTwo.Span.LineData.survives
#print axioms PhaseTwo.Span.LineData.survives
#check @PhaseTwo.Span.Samples.survives
#print axioms PhaseTwo.Span.Samples.survives
#check @PhaseTwo.Span.OddDirection
#print axioms PhaseTwo.Span.OddDirection
#check @PhaseTwo.Span.LineData.even_short
#print axioms PhaseTwo.Span.LineData.even_short
#check @PhaseTwo.Span.LineData.short_parity
#print axioms PhaseTwo.Span.LineData.short_parity
#check @PhaseTwo.Span.LineData.odd_direction
#print axioms PhaseTwo.Span.LineData.odd_direction
#check @PhaseTwo.Span.Axis.shift
#print axioms PhaseTwo.Span.Axis.shift
#check @PhaseTwo.Span.OddDirection.passive
#print axioms PhaseTwo.Span.OddDirection.passive
#check @PhaseTwo.Span.OddDirection.torus
#print axioms PhaseTwo.Span.OddDirection.torus
#check @PhaseTwo.Span.OddDirection.translate
#print axioms PhaseTwo.Span.OddDirection.translate
#check @PhaseTwo.Span.OddDirection.refines
#print axioms PhaseTwo.Span.OddDirection.refines
#check @PhaseTwo.Span.Block.fixes
#print axioms PhaseTwo.Span.Block.fixes
#check @PhaseTwo.Span.OddDirection.away
#print axioms PhaseTwo.Span.OddDirection.away
#check @PhaseTwo.Span.OddDirection.general
#print axioms PhaseTwo.Span.OddDirection.general
#check @PhaseTwo.Span.Samples.killed
#print axioms PhaseTwo.Span.Samples.killed
#check @PhaseTwo.Span.Packet.sparse
#print axioms PhaseTwo.Span.Packet.sparse
#check @PhaseTwo.Span.Packet.nonflat
#print axioms PhaseTwo.Span.Packet.nonflat
#check @PhaseTwo.Span.Block.total
#print axioms PhaseTwo.Span.Block.total
#check @PhaseTwo.Span.Block.total_torus
#print axioms PhaseTwo.Span.Block.total_torus
#check @PhaseTwo.Span.Block.total_root
#print axioms PhaseTwo.Span.Block.total_root
#check @PhaseTwo.Span.Block.total_stable
#print axioms PhaseTwo.Span.Block.total_stable
#check @PhaseTwo.Span.Block.total_line
#print axioms PhaseTwo.Span.Block.total_line
#check @PhaseTwo.Span.Block.total_support
#print axioms PhaseTwo.Span.Block.total_support
#check @PhaseTwo.Span.LongPeak
#print axioms PhaseTwo.Span.LongPeak
#check @PhaseTwo.Span.Block.decompose
#print axioms PhaseTwo.Span.Block.decompose
#check @PhaseTwo.Span.long_peak
#print axioms PhaseTwo.Span.long_peak
#check @PhaseTwo.Span.LongPeak.heights
#print axioms PhaseTwo.Span.LongPeak.heights
#check @PhaseTwo.Span.LongPeak.fixed
#print axioms PhaseTwo.Span.LongPeak.fixed
#check @PhaseTwo.Span.LongPeak.proj
#print axioms PhaseTwo.Span.LongPeak.proj
#check @PhaseTwo.Span.Block.longSide
#print axioms PhaseTwo.Span.Block.longSide
#check @PhaseTwo.Span.LongPeak.dense
#print axioms PhaseTwo.Span.LongPeak.dense
#check @PhaseTwo.Span.LongData
#print axioms PhaseTwo.Span.LongData
#check @PhaseTwo.Span.long_data
#print axioms PhaseTwo.Span.long_data
#check @PhaseTwo.Span.LongData.e
#print axioms PhaseTwo.Span.LongData.e
#check @PhaseTwo.Span.LongData.f
#print axioms PhaseTwo.Span.LongData.f
#check @PhaseTwo.Span.LongData.φ
#print axioms PhaseTwo.Span.LongData.φ
#check @PhaseTwo.Span.LongData.e_weight
#print axioms PhaseTwo.Span.LongData.e_weight
#check @PhaseTwo.Span.LongData.f_weight
#print axioms PhaseTwo.Span.LongData.f_weight
#check @PhaseTwo.Span.LongData.e_core
#print axioms PhaseTwo.Span.LongData.e_core
#check @PhaseTwo.Span.LongData.f_core
#print axioms PhaseTwo.Span.LongData.f_core
#check @PhaseTwo.Span.LongData.flip
#print axioms PhaseTwo.Span.LongData.flip
#check @PhaseTwo.Span.LongData.proj
#print axioms PhaseTwo.Span.LongData.proj
#check @PhaseTwo.Span.LongData.φ_f
#print axioms PhaseTwo.Span.LongData.φ_f
#check @PhaseTwo.Span.LongData.φ_e
#print axioms PhaseTwo.Span.LongData.φ_e
#check @PhaseTwo.Span.LongData.cell
#print axioms PhaseTwo.Span.LongData.cell
#check @PhaseTwo.Span.LongData.symm
#print axioms PhaseTwo.Span.LongData.symm
#check @PhaseTwo.Span.LongData.U
#print axioms PhaseTwo.Span.LongData.U
#check @PhaseTwo.Span.LongData.L
#print axioms PhaseTwo.Span.LongData.L
#check @PhaseTwo.Span.LongData.U_mem
#print axioms PhaseTwo.Span.LongData.U_mem
#check @PhaseTwo.Span.LongData.symmetric
#print axioms PhaseTwo.Span.LongData.symmetric
#check @PhaseTwo.Span.LongData.L_mul
#print axioms PhaseTwo.Span.LongData.L_mul
#check @PhaseTwo.Span.LongData.U_mul
#print axioms PhaseTwo.Span.LongData.U_mul
#check @PhaseTwo.Span.Block.flat_even
#print axioms PhaseTwo.Span.Block.flat_even
#check @PhaseTwo.Span.Block.toral_flat
#print axioms PhaseTwo.Span.Block.toral_flat
#check @PhaseTwo.Span.Block.displaced
#print axioms PhaseTwo.Span.Block.displaced
#check @PhaseTwo.Span.LongData.kills
#print axioms PhaseTwo.Span.LongData.kills
#check @PhaseTwo.Span.LongData.torus
#print axioms PhaseTwo.Span.LongData.torus
#check @PhaseTwo.Span.LongData.null
#print axioms PhaseTwo.Span.LongData.null
#check @PhaseTwo.Span.Block.nodes
#print axioms PhaseTwo.Span.Block.nodes
#check @PhaseTwo.Span.Block.node_iff
#print axioms PhaseTwo.Span.Block.node_iff
#check @PhaseTwo.Span.LongAxis
#print axioms PhaseTwo.Span.LongAxis
#check @PhaseTwo.Span.projection_line
#print axioms PhaseTwo.Span.projection_line
#check @PhaseTwo.Span.LongData.axis
#print axioms PhaseTwo.Span.LongData.axis
#check @PhaseTwo.Span.LongFrame
#print axioms PhaseTwo.Span.LongFrame
#check @PhaseTwo.Span.long_frame
#print axioms PhaseTwo.Span.long_frame
#check @PhaseTwo.Span.LongFrame.j
#print axioms PhaseTwo.Span.LongFrame.j
#check @PhaseTwo.Span.LongFrame.proj
#print axioms PhaseTwo.Span.LongFrame.proj
#check @PhaseTwo.Span.LongFrame.proj_eq
#print axioms PhaseTwo.Span.LongFrame.proj_eq
#check @PhaseTwo.Span.LongFrame.pick
#print axioms PhaseTwo.Span.LongFrame.pick
#check @PhaseTwo.Span.LongFrame.proj_mem
#print axioms PhaseTwo.Span.LongFrame.proj_mem
#check @PhaseTwo.Span.LongData.annihilate
#print axioms PhaseTwo.Span.LongData.annihilate
#check @PhaseTwo.Span.LongFrame.resolve
#print axioms PhaseTwo.Span.LongFrame.resolve
#check @PhaseTwo.Span.alternating_sum
#print axioms PhaseTwo.Span.alternating_sum
#check @PhaseTwo.Span.LongData.pair
#print axioms PhaseTwo.Span.LongData.pair
#check @PhaseTwo.Span.LongData.flip_pair
#print axioms PhaseTwo.Span.LongData.flip_pair
#check @PhaseTwo.Span.LongData.move_pair
#print axioms PhaseTwo.Span.LongData.move_pair
#check @PhaseTwo.Span.LongData.symmetric_at
#print axioms PhaseTwo.Span.LongData.symmetric_at
#check @PhaseTwo.Span.LongFrame.side
#print axioms PhaseTwo.Span.LongFrame.side
#check @PhaseTwo.Span.LongFrame.coeff
#print axioms PhaseTwo.Span.LongFrame.coeff
#check @PhaseTwo.Span.LongFrame.expand
#print axioms PhaseTwo.Span.LongFrame.expand
#check @PhaseTwo.Span.LongFrame.alternating
#print axioms PhaseTwo.Span.LongFrame.alternating
#check @PhaseTwo.Span.Block.two_shorts
#print axioms PhaseTwo.Span.Block.two_shorts
#check @PhaseTwo.Span.Packet.touch
#print axioms PhaseTwo.Span.Packet.touch
#check @PhaseTwo.Span.Packet.orient
#print axioms PhaseTwo.Span.Packet.orient
#check @PhaseTwo.Span.Packet.unique_touch
#print axioms PhaseTwo.Span.Packet.unique_touch
#check @PhaseTwo.Span.Packet.no_flip
#print axioms PhaseTwo.Span.Packet.no_flip
#check @PhaseTwo.Span.LongAxis.pos_ne
#print axioms PhaseTwo.Span.LongAxis.pos_ne
#check @PhaseTwo.Span.LongAxis.neg_ne
#print axioms PhaseTwo.Span.LongAxis.neg_ne
#check @PhaseTwo.Span.LongAxis.low
#print axioms PhaseTwo.Span.LongAxis.low
#check @PhaseTwo.Span.LongAxis.high
#print axioms PhaseTwo.Span.LongAxis.high
#check @PhaseTwo.Span.Packet.n
#print axioms PhaseTwo.Span.Packet.n
#check @PhaseTwo.Span.Packet.n_spec
#print axioms PhaseTwo.Span.Packet.n_spec
#check @PhaseTwo.Span.Packet.alternating_base
#print axioms PhaseTwo.Span.Packet.alternating_base
#check @PhaseTwo.Span.Packet.alternating
#print axioms PhaseTwo.Span.Packet.alternating
#check @PhaseTwo.Span.symmetric_sum
#print axioms PhaseTwo.Span.symmetric_sum
#check @PhaseTwo.Span.square_sum
#print axioms PhaseTwo.Span.square_sum
#check @PhaseTwo.Span.LongFrame.trace
#print axioms PhaseTwo.Span.LongFrame.trace
#check @PhaseTwo.Span.LongData.coefficient
#print axioms PhaseTwo.Span.LongData.coefficient
#check @PhaseTwo.Span.LongFrame.entry
#print axioms PhaseTwo.Span.LongFrame.entry
#check @PhaseTwo.Span.LongData.eval
#print axioms PhaseTwo.Span.LongData.eval
#check @PhaseTwo.Span.LongFrame.norm
#print axioms PhaseTwo.Span.LongFrame.norm
#check @PhaseTwo.Span.Packet.trace
#print axioms PhaseTwo.Span.Packet.trace
#check @PhaseTwo.Span.LogWeight
#print axioms PhaseTwo.Span.LogWeight
#check @PhaseTwo.Span.LogWeight.mul
#print axioms PhaseTwo.Span.LogWeight.mul
#check @PhaseTwo.Span.LogWeight.square
#print axioms PhaseTwo.Span.LogWeight.square
#check @PhaseTwo.Span.eigen_evaluate
#print axioms PhaseTwo.Span.eigen_evaluate
#check @PhaseTwo.Span.square_torus
#print axioms PhaseTwo.Span.square_torus
#check @PhaseTwo.Span.Block.flat_no_step
#print axioms PhaseTwo.Span.Block.flat_no_step
#check @PhaseTwo.Span.Block.flat_congr
#print axioms PhaseTwo.Span.Block.flat_congr
#check @PhaseTwo.Span.LongData.right
#print axioms PhaseTwo.Span.LongData.right
#check @PhaseTwo.Span.LongData.left
#print axioms PhaseTwo.Span.LongData.left
#check @PhaseTwo.Span.LongData.log
#print axioms PhaseTwo.Span.LongData.log
#check @PhaseTwo.Span.LongData.rank_one
#print axioms PhaseTwo.Span.LongData.rank_one
#check @PhaseTwo.Span.LongData.rank_value
#print axioms PhaseTwo.Span.LongData.rank_value
#check @PhaseTwo.Span.LongData.square_root
#print axioms PhaseTwo.Span.LongData.square_root
#check @PhaseTwo.Span.Packet.flat
#print axioms PhaseTwo.Span.Packet.flat
#check @PhaseTwo.Span.Packet.active_pos
#print axioms PhaseTwo.Span.Packet.active_pos
#check @PhaseTwo.Span.Packet.active_signed
#print axioms PhaseTwo.Span.Packet.active_signed
#check @PhaseTwo.Span.AtVertex
#print axioms PhaseTwo.Span.AtVertex
#check @PhaseTwo.Span.AtVertex.long
#print axioms PhaseTwo.Span.AtVertex.long
#check @PhaseTwo.Span.AtVertex.short
#print axioms PhaseTwo.Span.AtVertex.short
#check @PhaseTwo.Span.Compatible
#print axioms PhaseTwo.Span.Compatible
#check @PhaseTwo.Span.AtVertex.mem
#print axioms PhaseTwo.Span.AtVertex.mem
#check @PhaseTwo.Span.Packet.bound_of_characters
#print axioms PhaseTwo.Span.Packet.bound_of_characters
#check @PhaseTwo.Span.ContainsSupported
#print axioms PhaseTwo.Span.ContainsSupported
#check @PhaseTwo.Span.ContainsSupported.lines
#print axioms PhaseTwo.Span.ContainsSupported.lines
#check @PhaseTwo.Span.unsupported_pair
#print axioms PhaseTwo.Span.unsupported_pair
#check @PhaseTwo.Span.unsupported_fixed
#print axioms PhaseTwo.Span.unsupported_fixed
#check @PhaseTwo.Span.unsupported_commute
#print axioms PhaseTwo.Span.unsupported_commute
#check @PhaseTwo.Span.Packet.containment
#print axioms PhaseTwo.Span.Packet.containment
#check @PhaseTwo.Span.Fourth
#print axioms PhaseTwo.Span.Fourth
#check @PhaseTwo.Span.OnOrbit
#print axioms PhaseTwo.Span.OnOrbit
#check @PhaseTwo.Span.Packet.fourth
#print axioms PhaseTwo.Span.Packet.fourth
#check @PhaseTwo.Span.oppPoint
#print axioms PhaseTwo.Span.oppPoint
#check @PhaseTwo.Span.oppFunction
#print axioms PhaseTwo.Span.oppFunction
#check @PhaseTwo.Span.opp_eval
#print axioms PhaseTwo.Span.opp_eval
#check @PhaseTwo.Span.opp_mul
#print axioms PhaseTwo.Span.opp_mul
#check @PhaseTwo.Span.opp_twice
#print axioms PhaseTwo.Span.opp_twice
#check @PhaseTwo.Span.opp_lower
#print axioms PhaseTwo.Span.opp_lower
#check @PhaseTwo.Span.opposite_minor
#print axioms PhaseTwo.Span.opposite_minor
#check @PhaseTwo.Span.Fourth.opposite
#print axioms PhaseTwo.Span.Fourth.opposite
#check @PhaseTwo.Span.fourth_add
#print axioms PhaseTwo.Span.fourth_add
#check @PhaseTwo.Span.fourthSpace
#print axioms PhaseTwo.Span.fourthSpace
#check @PhaseTwo.Span.FourthProjection
#print axioms PhaseTwo.Span.FourthProjection
#check @PhaseTwo.Span.fourth_projection
#print axioms PhaseTwo.Span.fourth_projection
#check @PhaseTwo.Span.fourth_sum
#print axioms PhaseTwo.Span.fourth_sum
#check @PhaseTwo.Span.point_on
#print axioms PhaseTwo.Span.point_on
#check @PhaseTwo.Span.OnOrbit.opp
#print axioms PhaseTwo.Span.OnOrbit.opp
#check @PhaseTwo.Span.Packet.fourth_left
#print axioms PhaseTwo.Span.Packet.fourth_left
#check @PhaseTwo.Span.kernel4
#print axioms PhaseTwo.Span.kernel4
#check @PhaseTwo.Span.Packet.fourth_right_value
#print axioms PhaseTwo.Span.Packet.fourth_right_value
#check @PhaseTwo.Span.Packet.fourth_left_value
#print axioms PhaseTwo.Span.Packet.fourth_left_value
#check @PhaseTwo.Span.expansion4
#print axioms PhaseTwo.Span.expansion4
#check @PhaseTwo.Span.Packet.kernel4_expansion
#print axioms PhaseTwo.Span.Packet.kernel4_expansion
#check @PhaseTwo.Span.fourth_inj
#print axioms PhaseTwo.Span.fourth_inj
#check @PhaseTwo.Span.axes4
#print axioms PhaseTwo.Span.axes4
#check @PhaseTwo.Span.Stationary
#print axioms PhaseTwo.Span.Stationary
#check @PhaseTwo.Span.Rooted
#print axioms PhaseTwo.Span.Rooted
#check @PhaseTwo.Span.Stationary.one
#print axioms PhaseTwo.Span.Stationary.one
#check @PhaseTwo.Span.Stationary.mul
#print axioms PhaseTwo.Span.Stationary.mul
#check @PhaseTwo.Span.Stationary.pow
#print axioms PhaseTwo.Span.Stationary.pow
#check @PhaseTwo.Span.Rooted.one
#print axioms PhaseTwo.Span.Rooted.one
#check @PhaseTwo.Span.Rooted.mul
#print axioms PhaseTwo.Span.Rooted.mul
#check @PhaseTwo.Span.Rooted.jet
#print axioms PhaseTwo.Span.Rooted.jet
#check @PhaseTwo.Span.Recorded
#print axioms PhaseTwo.Span.Recorded
#check @PhaseTwo.Span.Recorded.add
#print axioms PhaseTwo.Span.Recorded.add
#check @PhaseTwo.Span.vertex_diagonal
#print axioms PhaseTwo.Span.vertex_diagonal
#check @PhaseTwo.Span.diagonal4
#print axioms PhaseTwo.Span.diagonal4
#check @PhaseTwo.Span.Packet.rooted
#print axioms PhaseTwo.Span.Packet.rooted
#check @PhaseTwo.Span.Recorded.zero
#print axioms PhaseTwo.Span.Recorded.zero
#check @PhaseTwo.Span.EvenWeight.log
#print axioms PhaseTwo.Span.EvenWeight.log
#check @PhaseTwo.Span.dominant_fourth
#print axioms PhaseTwo.Span.dominant_fourth
#check @PhaseTwo.Span.AtVertex.corrected
#print axioms PhaseTwo.Span.AtVertex.corrected
#check @PhaseTwo.Span.prod_derivative
#print axioms PhaseTwo.Span.prod_derivative
#check @PhaseTwo.Span.prod_sq
#print axioms PhaseTwo.Span.prod_sq
#check @PhaseTwo.Span.sum_sq
#print axioms PhaseTwo.Span.sum_sq
#check @PhaseTwo.Span.rooted_of_trace
#print axioms PhaseTwo.Span.rooted_of_trace
#check @PhaseTwo.Span.LogWeight.unit
#print axioms PhaseTwo.Span.LogWeight.unit
#check @PhaseTwo.Span.LogWeight.prod
#print axioms PhaseTwo.Span.LogWeight.prod
#check @PhaseTwo.Span.Block.mark
#print axioms PhaseTwo.Span.Block.mark
#check @PhaseTwo.Span.AtVertex.record
#print axioms PhaseTwo.Span.AtVertex.record
#check @PhaseTwo.Span.Block.even_short
#print axioms PhaseTwo.Span.Block.even_short
#check @PhaseTwo.Span.Block.orthogonal_pair
#print axioms PhaseTwo.Span.Block.orthogonal_pair
#check @PhaseTwo.Span.Block.short_coroot
#print axioms PhaseTwo.Span.Block.short_coroot
#check @PhaseTwo.Span.Block.reflect_pair
#print axioms PhaseTwo.Span.Block.reflect_pair
#check @PhaseTwo.Span.Block.odd_long
#print axioms PhaseTwo.Span.Block.odd_long
#check @PhaseTwo.Span.Block.mark_pos
#print axioms PhaseTwo.Span.Block.mark_pos
#check @PhaseTwo.Span.Block.mark_long
#print axioms PhaseTwo.Span.Block.mark_long
#check @PhaseTwo.Span.Block.mark_short
#print axioms PhaseTwo.Span.Block.mark_short
#check @PhaseTwo.Span.Corrects
#print axioms PhaseTwo.Span.Corrects
#check @PhaseTwo.Span.Block.mark_corrects
#print axioms PhaseTwo.Span.Block.mark_corrects
#check @PhaseTwo.Span.Axes
#print axioms PhaseTwo.Span.Axes
#check @PhaseTwo.Span.exists_axes
#print axioms PhaseTwo.Span.exists_axes
#check @PhaseTwo.Span.Axes.exists
#print axioms PhaseTwo.Span.Axes.exists
#check @PhaseTwo.Span.Axes.pair_zero
#print axioms PhaseTwo.Span.Axes.pair_zero
#check @PhaseTwo.Span.Axes.axis_even
#print axioms PhaseTwo.Span.Axes.axis_even
#check @PhaseTwo.Span.Axes.parallel
#print axioms PhaseTwo.Span.Axes.parallel
#check @PhaseTwo.Span.Axes.permute
#print axioms PhaseTwo.Span.Axes.permute
#check @PhaseTwo.Span.Axes.long_touches
#print axioms PhaseTwo.Span.Axes.long_touches
#check @PhaseTwo.Span.Axes.orthogonal_long
#print axioms PhaseTwo.Span.Axes.orthogonal_long
#check @PhaseTwo.Span.Axes.orthogonal
#print axioms PhaseTwo.Span.Axes.orthogonal
#check @PhaseTwo.Span.Axes.coeff
#print axioms PhaseTwo.Span.Axes.coeff
#check @PhaseTwo.Span.Axes.projection
#print axioms PhaseTwo.Span.Axes.projection
#check @PhaseTwo.Span.Axes.project_axis
#print axioms PhaseTwo.Span.Axes.project_axis
#check @PhaseTwo.Span.Axes.project
#print axioms PhaseTwo.Span.Axes.project
#check @PhaseTwo.Span.Axes.projection_corrects
#print axioms PhaseTwo.Span.Axes.projection_corrects
#check @PhaseTwo.Span.Axes.total_even
#print axioms PhaseTwo.Span.Axes.total_even
#check @PhaseTwo.Span.AtVertex.projection
#print axioms PhaseTwo.Span.AtVertex.projection
#check @PhaseTwo.Span.Block.component_eq
#print axioms PhaseTwo.Span.Block.component_eq
#check @PhaseTwo.Span.CorrectedSet
#print axioms PhaseTwo.Span.CorrectedSet
#check @PhaseTwo.Span.CorrectedSet.union_all
#print axioms PhaseTwo.Span.CorrectedSet.union_all
#check @PhaseTwo.Span.AtVertex.singleton
#print axioms PhaseTwo.Span.AtVertex.singleton
#check @PhaseTwo.Span.AtVertex.characters
#print axioms PhaseTwo.Span.AtVertex.characters
#check @PhaseTwo.Span.bound
#print axioms PhaseTwo.Span.bound
#check @PhaseTwo.Span.vertex
#print axioms PhaseTwo.Span.vertex
#check @PhaseTwo.Span.tangent_equiv
#print axioms PhaseTwo.Span.tangent_equiv
