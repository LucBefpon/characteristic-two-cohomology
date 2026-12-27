import PhaseTwo.Multiplicity

-- MultiplicityDegree
#check @PhaseTwo.Multiplicity.model_rank
#print axioms PhaseTwo.Multiplicity.model_rank
#check @PhaseTwo.Multiplicity.model_degree
#print axioms PhaseTwo.Multiplicity.model_degree
#check @PhaseTwo.Multiplicity.paired_degree
#print axioms PhaseTwo.Multiplicity.paired_degree

-- MultiplicityGeneric
#check @PhaseTwo.Multiplicity.generic_is_field
#print axioms PhaseTwo.Multiplicity.generic_is_field

-- MultiplicityRank
#check @PhaseTwo.Multiplicity.proper_of_tangent
#print axioms PhaseTwo.Multiplicity.proper_of_tangent
#check @PhaseTwo.Multiplicity.subalgebra_rank
#print axioms PhaseTwo.Multiplicity.subalgebra_rank
#check @PhaseTwo.Multiplicity.generic_kill
#print axioms PhaseTwo.Multiplicity.generic_kill

-- MultiplicityNormal
#check @PhaseTwo.Multiplicity.normal_kill
#print axioms PhaseTwo.Multiplicity.normal_kill

-- MultiplicityOrbit
#check @PhaseTwo.Multiplicity.tangent_kill
#print axioms PhaseTwo.Multiplicity.tangent_kill
#check @PhaseTwo.Multiplicity.tangent_normal_kill
#print axioms PhaseTwo.Multiplicity.tangent_normal_kill
#check @PhaseTwo.Multiplicity.tangent_reduced_normal
#print axioms PhaseTwo.Multiplicity.tangent_reduced_normal
#check @PhaseTwo.Multiplicity.tangent_generic_reduced
#print axioms PhaseTwo.Multiplicity.tangent_generic_reduced
#check @PhaseTwo.Multiplicity.tangent_injective_of_normal
#print axioms PhaseTwo.Multiplicity.tangent_injective_of_normal
#check @PhaseTwo.Multiplicity.tangent_iso_of_normal
#print axioms PhaseTwo.Multiplicity.tangent_iso_of_normal

-- MultiplicityDifference
#check @PhaseTwo.Multiplicity.Sequence
#print axioms PhaseTwo.Multiplicity.Sequence
#check @PhaseTwo.Multiplicity.diff
#print axioms PhaseTwo.Multiplicity.diff
#check @PhaseTwo.Multiplicity.diff_add
#print axioms PhaseTwo.Multiplicity.diff_add
#check @PhaseTwo.Multiplicity.diff_sub
#print axioms PhaseTwo.Multiplicity.diff_sub
#check @PhaseTwo.Multiplicity.diff_shift
#print axioms PhaseTwo.Multiplicity.diff_shift
#check @PhaseTwo.Multiplicity.diff_derivative
#print axioms PhaseTwo.Multiplicity.diff_derivative
#check @PhaseTwo.Multiplicity.Reaches
#print axioms PhaseTwo.Multiplicity.Reaches
#check @PhaseTwo.Multiplicity.Numerical
#print axioms PhaseTwo.Multiplicity.Numerical
#check @PhaseTwo.Multiplicity.Reaches.constant
#print axioms PhaseTwo.Multiplicity.Reaches.constant
#check @PhaseTwo.Multiplicity.Reaches.next
#print axioms PhaseTwo.Multiplicity.Reaches.next
#check @PhaseTwo.Multiplicity.Reaches.increase
#print axioms PhaseTwo.Multiplicity.Reaches.increase
#check @PhaseTwo.Multiplicity.Reaches.previous
#print axioms PhaseTwo.Multiplicity.Reaches.previous
#check @PhaseTwo.Multiplicity.Reaches.shift_iff
#print axioms PhaseTwo.Multiplicity.Reaches.shift_iff
#check @PhaseTwo.Multiplicity.Reaches.add
#print axioms PhaseTwo.Multiplicity.Reaches.add
#check @PhaseTwo.Multiplicity.Reaches.sub
#print axioms PhaseTwo.Multiplicity.Reaches.sub
#check @PhaseTwo.Multiplicity.Numerical.add
#print axioms PhaseTwo.Multiplicity.Numerical.add
#check @PhaseTwo.Multiplicity.Numerical.shift_iff
#print axioms PhaseTwo.Multiplicity.Numerical.shift_iff
#check @PhaseTwo.Multiplicity.Numerical.of_derivative
#print axioms PhaseTwo.Multiplicity.Numerical.of_derivative

-- MultiplicityLeading
#check @PhaseTwo.Multiplicity.eventual_negative
#print axioms PhaseTwo.Multiplicity.eventual_negative
#check @PhaseTwo.Multiplicity.Reaches.nonneg
#print axioms PhaseTwo.Multiplicity.Reaches.nonneg
#check @PhaseTwo.Multiplicity.Reaches.compare
#print axioms PhaseTwo.Multiplicity.Reaches.compare
#check @PhaseTwo.Multiplicity.Numerical.bounded
#print axioms PhaseTwo.Multiplicity.Numerical.bounded
#check @PhaseTwo.Multiplicity.Numerical.positive
#print axioms PhaseTwo.Multiplicity.Numerical.positive
#check @PhaseTwo.Multiplicity.Reaches.unique
#print axioms PhaseTwo.Multiplicity.Reaches.unique

-- MultiplicityPieces
#check @PhaseTwo.Multiplicity.Tangent
#print axioms PhaseTwo.Multiplicity.Tangent
#check @PhaseTwo.Multiplicity.piece
#print axioms PhaseTwo.Multiplicity.piece
#check @PhaseTwo.Multiplicity.mem_piece
#print axioms PhaseTwo.Multiplicity.mem_piece
#check @PhaseTwo.Multiplicity.project_piece
#print axioms PhaseTwo.Multiplicity.project_piece
#check @PhaseTwo.Multiplicity.project_of_piece
#print axioms PhaseTwo.Multiplicity.project_of_piece
#check @PhaseTwo.Multiplicity.project_eq
#print axioms PhaseTwo.Multiplicity.project_eq
#check @PhaseTwo.Multiplicity.mul_piece
#print axioms PhaseTwo.Multiplicity.mul_piece
#check @PhaseTwo.Multiplicity.project_mul
#print axioms PhaseTwo.Multiplicity.project_mul
#check @PhaseTwo.Multiplicity.project_mul_low
#print axioms PhaseTwo.Multiplicity.project_mul_low
#check @PhaseTwo.Multiplicity.project_square
#print axioms PhaseTwo.Multiplicity.project_square
#check @PhaseTwo.Multiplicity.of_degree_one
#print axioms PhaseTwo.Multiplicity.of_degree_one

-- MultiplicityIdeals
#check @PhaseTwo.Multiplicity.Graded
#print axioms PhaseTwo.Multiplicity.Graded
#check @PhaseTwo.Multiplicity.plus
#print axioms PhaseTwo.Multiplicity.plus
#check @PhaseTwo.Multiplicity.colon
#print axioms PhaseTwo.Multiplicity.colon
#check @PhaseTwo.Multiplicity.mem_colon
#print axioms PhaseTwo.Multiplicity.mem_colon
#check @PhaseTwo.Multiplicity.le_colon
#print axioms PhaseTwo.Multiplicity.le_colon
#check @PhaseTwo.Multiplicity.lt_plus
#print axioms PhaseTwo.Multiplicity.lt_plus
#check @PhaseTwo.Multiplicity.mem_plus
#print axioms PhaseTwo.Multiplicity.mem_plus
#check @PhaseTwo.Multiplicity.Graded.colon_ideal
#print axioms PhaseTwo.Multiplicity.Graded.colon_ideal
#check @PhaseTwo.Multiplicity.Graded.plus_ideal
#print axioms PhaseTwo.Multiplicity.Graded.plus_ideal
#check @PhaseTwo.Multiplicity.Graded.bot
#print axioms PhaseTwo.Multiplicity.Graded.bot
#check @PhaseTwo.Multiplicity.Graded.of_squares
#print axioms PhaseTwo.Multiplicity.Graded.of_squares
#check @PhaseTwo.Multiplicity.exists_part_not_mem
#print axioms PhaseTwo.Multiplicity.exists_part_not_mem
#check @PhaseTwo.Multiplicity.Graded.exists_piece
#print axioms PhaseTwo.Multiplicity.Graded.exists_piece
#check @PhaseTwo.Multiplicity.exists_homogeneous_denominator
#print axioms PhaseTwo.Multiplicity.exists_homogeneous_denominator

-- MultiplicityAnnihilator
#check @PhaseTwo.Multiplicity.Graded.socle
#print axioms PhaseTwo.Multiplicity.Graded.socle

-- MultiplicityLayer
#check @PhaseTwo.Multiplicity.finrank_sup_range
#print axioms PhaseTwo.Multiplicity.finrank_sup_range
#check @PhaseTwo.Multiplicity.relations
#print axioms PhaseTwo.Multiplicity.relations
#check @PhaseTwo.Multiplicity.mem_relations
#print axioms PhaseTwo.Multiplicity.mem_relations
#check @PhaseTwo.Multiplicity.layer
#print axioms PhaseTwo.Multiplicity.layer
#check @PhaseTwo.Multiplicity.times
#print axioms PhaseTwo.Multiplicity.times
#check @PhaseTwo.Multiplicity.times_comap
#print axioms PhaseTwo.Multiplicity.times_comap
#check @PhaseTwo.Multiplicity.times_range
#print axioms PhaseTwo.Multiplicity.times_range
#check @PhaseTwo.Multiplicity.layer_low
#print axioms PhaseTwo.Multiplicity.layer_low
#check @PhaseTwo.Multiplicity.layer_add
#print axioms PhaseTwo.Multiplicity.layer_add

-- MultiplicityNumerical
#check @PhaseTwo.Multiplicity.count
#print axioms PhaseTwo.Multiplicity.count
#check @PhaseTwo.Multiplicity.count_zero
#print axioms PhaseTwo.Multiplicity.count_zero
#check @PhaseTwo.Multiplicity.count_succ
#print axioms PhaseTwo.Multiplicity.count_succ
#check @PhaseTwo.Multiplicity.layer_zero
#print axioms PhaseTwo.Multiplicity.layer_zero
#check @PhaseTwo.Multiplicity.count_recurrence
#print axioms PhaseTwo.Multiplicity.count_recurrence
#check @PhaseTwo.Multiplicity.count_numerical
#print axioms PhaseTwo.Multiplicity.count_numerical
#check @PhaseTwo.Multiplicity.layer_nonneg
#print axioms PhaseTwo.Multiplicity.layer_nonneg
#check @PhaseTwo.Multiplicity.count_nonneg
#print axioms PhaseTwo.Multiplicity.count_nonneg
#check @PhaseTwo.Multiplicity.count_positive
#print axioms PhaseTwo.Multiplicity.count_positive
#check @PhaseTwo.Multiplicity.count_antitone
#print axioms PhaseTwo.Multiplicity.count_antitone

-- MultiplicityComparison
#check @PhaseTwo.Multiplicity.hypersurface_drop
#print axioms PhaseTwo.Multiplicity.hypersurface_drop
#check @PhaseTwo.Multiplicity.count_compare
#print axioms PhaseTwo.Multiplicity.count_compare
#check @PhaseTwo.Multiplicity.common_difference
#print axioms PhaseTwo.Multiplicity.common_difference

-- MultiplicitySamuel
#check @PhaseTwo.Multiplicity.Rational
#print axioms PhaseTwo.Multiplicity.Rational
#check @PhaseTwo.Multiplicity.hilbertSamuel
#print axioms PhaseTwo.Multiplicity.hilbertSamuel
#check @PhaseTwo.Multiplicity.HasMultiplicity
#print axioms PhaseTwo.Multiplicity.HasMultiplicity
#check @PhaseTwo.Multiplicity.multiplicity
#print axioms PhaseTwo.Multiplicity.multiplicity
#check @PhaseTwo.Multiplicity.HasMultiplicity.value
#print axioms PhaseTwo.Multiplicity.HasMultiplicity.value
#check @PhaseTwo.Multiplicity.Rational.finite
#print axioms PhaseTwo.Multiplicity.Rational.finite

-- MultiplicityJets
#check @PhaseTwo.Multiplicity.jetMap
#print axioms PhaseTwo.Multiplicity.jetMap
#check @PhaseTwo.Multiplicity.jetMap_surj
#print axioms PhaseTwo.Multiplicity.jetMap_surj
#check @PhaseTwo.Multiplicity.jetMap_zero
#print axioms PhaseTwo.Multiplicity.jetMap_zero
#check @PhaseTwo.Multiplicity.jet_equiv
#print axioms PhaseTwo.Multiplicity.jet_equiv
#check @PhaseTwo.Multiplicity.tangent_noetherian
#print axioms PhaseTwo.Multiplicity.tangent_noetherian
#check @PhaseTwo.Multiplicity.Rational.finite_piece
#print axioms PhaseTwo.Multiplicity.Rational.finite_piece
#check @PhaseTwo.Multiplicity.hilbert_zero
#print axioms PhaseTwo.Multiplicity.hilbert_zero
#check @PhaseTwo.Multiplicity.Rational.hilbert_succ
#print axioms PhaseTwo.Multiplicity.Rational.hilbert_succ
#check @PhaseTwo.Multiplicity.Rational.jet_count
#print axioms PhaseTwo.Multiplicity.Rational.jet_count

-- MultiplicityTail
#check @PhaseTwo.Multiplicity.Above
#print axioms PhaseTwo.Multiplicity.Above
#check @PhaseTwo.Multiplicity.Above.add
#print axioms PhaseTwo.Multiplicity.Above.add
#check @PhaseTwo.Multiplicity.Above.zero
#print axioms PhaseTwo.Multiplicity.Above.zero
#check @PhaseTwo.Multiplicity.Above.of_piece
#print axioms PhaseTwo.Multiplicity.Above.of_piece
#check @PhaseTwo.Multiplicity.Above.mul_piece
#print axioms PhaseTwo.Multiplicity.Above.mul_piece
#check @PhaseTwo.Multiplicity.Above.mul
#print axioms PhaseTwo.Multiplicity.Above.mul
#check @PhaseTwo.Multiplicity.high
#print axioms PhaseTwo.Multiplicity.high
#check @PhaseTwo.Multiplicity.mem_high
#print axioms PhaseTwo.Multiplicity.mem_high
#check @PhaseTwo.Multiplicity.piece_pow
#print axioms PhaseTwo.Multiplicity.piece_pow
#check @PhaseTwo.Multiplicity.high_pow
#print axioms PhaseTwo.Multiplicity.high_pow
#check @PhaseTwo.Multiplicity.remainder
#print axioms PhaseTwo.Multiplicity.remainder

-- MultiplicityVertex
#check @PhaseTwo.Multiplicity.vertex
#print axioms PhaseTwo.Multiplicity.vertex
#check @PhaseTwo.Multiplicity.vertex_power
#print axioms PhaseTwo.Multiplicity.vertex_power
#check @PhaseTwo.Multiplicity.vertex_mem
#print axioms PhaseTwo.Multiplicity.vertex_mem
#check @PhaseTwo.Multiplicity.vertex_rational
#print axioms PhaseTwo.Multiplicity.vertex_rational
#check @PhaseTwo.Multiplicity.jetSymbol
#print axioms PhaseTwo.Multiplicity.jetSymbol
#check @PhaseTwo.Multiplicity.jetSymbol_kernel
#print axioms PhaseTwo.Multiplicity.jetSymbol_kernel
#check @PhaseTwo.Multiplicity.jetSymbol_range
#print axioms PhaseTwo.Multiplicity.jetSymbol_range
#check @PhaseTwo.Multiplicity.vertex_jet_count
#print axioms PhaseTwo.Multiplicity.vertex_jet_count

-- MultiplicityEqual
#check @PhaseTwo.Multiplicity.Rational.numerical
#print axioms PhaseTwo.Multiplicity.Rational.numerical
#check @PhaseTwo.Multiplicity.Rational.hasMultiplicity
#print axioms PhaseTwo.Multiplicity.Rational.hasMultiplicity
#check @PhaseTwo.Multiplicity.equal_differences
#print axioms PhaseTwo.Multiplicity.equal_differences
#check @PhaseTwo.Multiplicity.equal_multiplicities
#print axioms PhaseTwo.Multiplicity.equal_multiplicities

-- MultiplicityPoint
#check @PhaseTwo.Multiplicity.vertex_proper
#print axioms PhaseTwo.Multiplicity.vertex_proper
#check @PhaseTwo.Multiplicity.map_rational
#print axioms PhaseTwo.Multiplicity.map_rational
#check @PhaseTwo.Multiplicity.residual_point
#print axioms PhaseTwo.Multiplicity.residual_point
#check @PhaseTwo.Multiplicity.map_point
#print axioms PhaseTwo.Multiplicity.map_point

-- MultiplicityOrigins
#check @PhaseTwo.Multiplicity.groupVertex
#print axioms PhaseTwo.Multiplicity.groupVertex
#check @PhaseTwo.Multiplicity.lieVertex
#print axioms PhaseTwo.Multiplicity.lieVertex
#check @PhaseTwo.Multiplicity.groupProjection
#print axioms PhaseTwo.Multiplicity.groupProjection
#check @PhaseTwo.Multiplicity.groupProjection_surj
#print axioms PhaseTwo.Multiplicity.groupProjection_surj
#check @PhaseTwo.Multiplicity.groupVertex_map
#print axioms PhaseTwo.Multiplicity.groupVertex_map
#check @PhaseTwo.Multiplicity.group_rational
#print axioms PhaseTwo.Multiplicity.group_rational
#check @PhaseTwo.Multiplicity.group_origin
#print axioms PhaseTwo.Multiplicity.group_origin
#check @PhaseTwo.Multiplicity.gradedQuot_piece
#print axioms PhaseTwo.Multiplicity.gradedQuot_piece
#check @PhaseTwo.Multiplicity.initial_variable
#print axioms PhaseTwo.Multiplicity.initial_variable
#check @PhaseTwo.Multiplicity.polynomial_origin
#print axioms PhaseTwo.Multiplicity.polynomial_origin
#check @PhaseTwo.Multiplicity.lie_origin
#print axioms PhaseTwo.Multiplicity.lie_origin

-- MultiplicityLength
#check @PhaseTwo.Multiplicity.length_of_scalar_action
#print axioms PhaseTwo.Multiplicity.length_of_scalar_action
#check @PhaseTwo.Multiplicity.Rational.length_equal
#print axioms PhaseTwo.Multiplicity.Rational.length_equal
#check @PhaseTwo.Multiplicity.Rational.length
#print axioms PhaseTwo.Multiplicity.Rational.length
#check @PhaseTwo.Multiplicity.Rational.hilbert_length
#print axioms PhaseTwo.Multiplicity.Rational.hilbert_length

-- Multiplicity
#check @PhaseTwo.Multiplicity.lengthSequence
#print axioms PhaseTwo.Multiplicity.lengthSequence
#check @PhaseTwo.Multiplicity.length_sequence
#print axioms PhaseTwo.Multiplicity.length_sequence
#check @PhaseTwo.Multiplicity.group_finite
#print axioms PhaseTwo.Multiplicity.group_finite
#check @PhaseTwo.Multiplicity.lie_finite
#print axioms PhaseTwo.Multiplicity.lie_finite
#check @PhaseTwo.Multiplicity.paired_differences
#print axioms PhaseTwo.Multiplicity.paired_differences
#check @PhaseTwo.Multiplicity.paired_multiplicity
#print axioms PhaseTwo.Multiplicity.paired_multiplicity
#check @PhaseTwo.Multiplicity.paired_lengths
#print axioms PhaseTwo.Multiplicity.paired_lengths
