import PhaseTwo.ToralWeight
import PhaseTwo.ToralOpen
import PhaseTwo.ToralLift
import PhaseTwo.ToralRank
import PhaseTwo.ToralLaurent
import PhaseTwo.ToralField
import PhaseTwo.ToralIndex
import PhaseTwo.ToralGeneration
import PhaseTwo.ToralRelative
import PhaseTwo.ToralRatio
import PhaseTwo.ToralStrip
import PhaseTwo.ToralRecover
import PhaseTwo.ToralDegree
import PhaseTwo.ToralImage
import PhaseTwo.ToralParcel
import PhaseTwo.ToralCover
import PhaseTwo.ToralSquares
import PhaseTwo.ToralChartImage
import PhaseTwo.ToralDown
import PhaseTwo.ToralOrigin
import PhaseTwo.ToralComparison
import PhaseTwo.ToralLocal
import PhaseTwo.ToralAway
import PhaseTwo.ToralEstimate
import PhaseTwo.ToralGraph

open PhaseTwo.Toral

#check @PhaseTwo.Toral.conjugated_minor
#print axioms PhaseTwo.Toral.conjugated_minor
#check @PhaseTwo.Toral.commutator_minor
#print axioms PhaseTwo.Toral.commutator_minor
#check @PhaseTwo.Toral.dominant_difference
#print axioms PhaseTwo.Toral.dominant_difference
#check @PhaseTwo.Toral.commutatorSet
#print axioms PhaseTwo.Toral.commutatorSet
#check @PhaseTwo.Toral.movingTangent
#print axioms PhaseTwo.Toral.movingTangent
#check @PhaseTwo.Toral.dense_commutators
#print axioms PhaseTwo.Toral.dense_commutators
#check @PhaseTwo.Toral.fixed_minors
#print axioms PhaseTwo.Toral.fixed_minors
#check @PhaseTwo.Toral.toral_zero
#print axioms PhaseTwo.Toral.toral_zero
#check @PhaseTwo.Toral.anti_le
#print axioms PhaseTwo.Toral.anti_le
#check @PhaseTwo.Toral.anti_bound
#print axioms PhaseTwo.Toral.anti_bound
#check @PhaseTwo.Toral.toral_tangent
#print axioms PhaseTwo.Toral.toral_tangent
#check @PhaseTwo.Toral.binaryMap
#print axioms PhaseTwo.Toral.binaryMap
#check @PhaseTwo.Toral.binaryMap_apply
#print axioms PhaseTwo.Toral.binaryMap_apply
#check @PhaseTwo.Toral.reduce_sub
#print axioms PhaseTwo.Toral.reduce_sub
#check @PhaseTwo.Toral.reduce_add
#print axioms PhaseTwo.Toral.reduce_add
#check @PhaseTwo.Toral.Nested
#print axioms PhaseTwo.Toral.Nested
#check @PhaseTwo.Toral.onDifference
#print axioms PhaseTwo.Toral.onDifference
#check @PhaseTwo.Toral.onDifference_range
#print axioms PhaseTwo.Toral.onDifference_range
#check @PhaseTwo.Toral.Nested.lift
#print axioms PhaseTwo.Toral.Nested.lift
#check @PhaseTwo.Toral.swap_pair
#print axioms PhaseTwo.Toral.swap_pair
#check @PhaseTwo.Toral.recordMap
#print axioms PhaseTwo.Toral.recordMap
#check @PhaseTwo.Toral.nested_even
#print axioms PhaseTwo.Toral.nested_even
#check @PhaseTwo.Toral.recordMap_injective
#print axioms PhaseTwo.Toral.recordMap_injective
#check @PhaseTwo.Toral.recordMap_rank
#print axioms PhaseTwo.Toral.recordMap_rank
#check @PhaseTwo.Toral.recordMap_rep
#print axioms PhaseTwo.Toral.recordMap_rep
#check @PhaseTwo.Toral.word
#print axioms PhaseTwo.Toral.word
#check @PhaseTwo.Toral.word_add
#print axioms PhaseTwo.Toral.word_add
#check @PhaseTwo.Toral.word_zero
#print axioms PhaseTwo.Toral.word_zero
#check @PhaseTwo.Toral.word_single
#print axioms PhaseTwo.Toral.word_single
#check @PhaseTwo.Toral.word_neg
#print axioms PhaseTwo.Toral.word_neg
#check @PhaseTwo.Toral.word_natural
#print axioms PhaseTwo.Toral.word_natural
#check @PhaseTwo.Toral.character_push
#print axioms PhaseTwo.Toral.character_push
#check @PhaseTwo.Toral.Generates
#print axioms PhaseTwo.Toral.Generates
#check @PhaseTwo.Toral.Recovered
#print axioms PhaseTwo.Toral.Recovered
#check @PhaseTwo.Toral.Recovered.mul
#print axioms PhaseTwo.Toral.Recovered.mul
#check @PhaseTwo.Toral.Recovered.of_mem
#print axioms PhaseTwo.Toral.Recovered.of_mem
#check @PhaseTwo.Toral.Recovered.congr
#print axioms PhaseTwo.Toral.Recovered.congr
#check @PhaseTwo.Toral.span_mul
#print axioms PhaseTwo.Toral.span_mul
#check @PhaseTwo.Toral.words_span
#print axioms PhaseTwo.Toral.words_span
#check @PhaseTwo.Toral.Recovered.field
#print axioms PhaseTwo.Toral.Recovered.field
#check @PhaseTwo.Toral.Known
#print axioms PhaseTwo.Toral.Known
#check @PhaseTwo.Toral.words_degree
#print axioms PhaseTwo.Toral.words_degree
#check @PhaseTwo.Toral.degree_bound
#print axioms PhaseTwo.Toral.degree_bound
#check @PhaseTwo.Toral.word_units
#print axioms PhaseTwo.Toral.word_units
#check @PhaseTwo.Toral.liftUnits
#print axioms PhaseTwo.Toral.liftUnits
#check @PhaseTwo.Toral.base_recovery
#print axioms PhaseTwo.Toral.base_recovery
#check @PhaseTwo.Toral.substitution_generates
#print axioms PhaseTwo.Toral.substitution_generates
#check @PhaseTwo.Toral.Relative
#print axioms PhaseTwo.Toral.Relative
#check @PhaseTwo.Toral.relative
#print axioms PhaseTwo.Toral.relative
#check @PhaseTwo.Toral.OrbitRing
#print axioms PhaseTwo.Toral.OrbitRing
#check @PhaseTwo.Toral.orbit_ring
#print axioms PhaseTwo.Toral.orbit_ring
#check @PhaseTwo.Toral.OrbitRing.origin
#print axioms PhaseTwo.Toral.OrbitRing.origin
#check @PhaseTwo.Toral.slice
#print axioms PhaseTwo.Toral.slice
#check @PhaseTwo.Toral.Relative.slice_eq
#print axioms PhaseTwo.Toral.Relative.slice_eq
#check @PhaseTwo.Toral.slice_regular
#print axioms PhaseTwo.Toral.slice_regular
#check @PhaseTwo.Toral.Relative.borel_ratio
#print axioms PhaseTwo.Toral.Relative.borel_ratio
#check @PhaseTwo.Toral.Relative.ratio
#print axioms PhaseTwo.Toral.Relative.ratio
#check @PhaseTwo.Toral.stripPull
#print axioms PhaseTwo.Toral.stripPull
#check @PhaseTwo.Toral.stripPull_at
#print axioms PhaseTwo.Toral.stripPull_at
#check @PhaseTwo.Toral.stripped_chart
#print axioms PhaseTwo.Toral.stripped_chart
#check @PhaseTwo.Toral.stripped_ne
#print axioms PhaseTwo.Toral.stripped_ne
#check @PhaseTwo.Toral.recover_character
#print axioms PhaseTwo.Toral.recover_character
#check @PhaseTwo.Toral.known_kernel
#print axioms PhaseTwo.Toral.known_kernel
#check @PhaseTwo.Toral.substitution_degree
#print axioms PhaseTwo.Toral.substitution_degree
#check @PhaseTwo.Toral.image_iff
#print axioms PhaseTwo.Toral.image_iff
#check @PhaseTwo.Toral.on_conj_iff
#print axioms PhaseTwo.Toral.on_conj_iff
#check @PhaseTwo.Toral.factor_projection
#print axioms PhaseTwo.Toral.factor_projection
#check @PhaseTwo.Toral.FiberImage
#print axioms PhaseTwo.Toral.FiberImage
#check @PhaseTwo.Toral.immersion_ext
#print axioms PhaseTwo.Toral.immersion_ext
#check @PhaseTwo.Toral.discValue
#print axioms PhaseTwo.Toral.discValue
#check @PhaseTwo.Toral.immersion_disc
#print axioms PhaseTwo.Toral.immersion_disc
#check @PhaseTwo.Toral.parcel_disc
#print axioms PhaseTwo.Toral.parcel_disc
#check @PhaseTwo.Toral.parcel_unit
#print axioms PhaseTwo.Toral.parcel_unit
#check @PhaseTwo.Toral.FiberImage.lift
#print axioms PhaseTwo.Toral.FiberImage.lift
#check @PhaseTwo.Toral.FiberImage.maps_onto
#print axioms PhaseTwo.Toral.FiberImage.maps_onto
#check @PhaseTwo.Toral.FiberImage.injective
#print axioms PhaseTwo.Toral.FiberImage.injective
#check @PhaseTwo.Toral.compare_point
#print axioms PhaseTwo.Toral.compare_point
#check @PhaseTwo.Toral.diagonal_poly
#print axioms PhaseTwo.Toral.diagonal_poly
#check @PhaseTwo.Toral.compare_range
#print axioms PhaseTwo.Toral.compare_range
#check @PhaseTwo.Toral.squares_away
#print axioms PhaseTwo.Toral.squares_away
#check @PhaseTwo.Toral.compare_squares
#print axioms PhaseTwo.Toral.compare_squares
#check @PhaseTwo.Toral.factor_iff
#print axioms PhaseTwo.Toral.factor_iff
#check @PhaseTwo.Toral.chart_image
#print axioms PhaseTwo.Toral.chart_image
#check @PhaseTwo.Toral.down_immersion
#print axioms PhaseTwo.Toral.down_immersion
#check @PhaseTwo.Toral.projection_origin
#print axioms PhaseTwo.Toral.projection_origin
#check @PhaseTwo.Toral.quotient_origin
#print axioms PhaseTwo.Toral.quotient_origin
#check @PhaseTwo.Toral.chart_origin
#print axioms PhaseTwo.Toral.chart_origin
#check @PhaseTwo.Toral.disc_origin
#print axioms PhaseTwo.Toral.disc_origin
#check @PhaseTwo.Toral.comparison
#print axioms PhaseTwo.Toral.comparison
#check @PhaseTwo.Toral.away_domain
#print axioms PhaseTwo.Toral.away_domain
#check @PhaseTwo.Toral.loc_inj
#print axioms PhaseTwo.Toral.loc_inj
#check @PhaseTwo.Toral.away_fractions
#print axioms PhaseTwo.Toral.away_fractions
#check @PhaseTwo.Toral.degree_bound_away
#print axioms PhaseTwo.Toral.degree_bound_away
#check @PhaseTwo.Toral.substitution_degree_away
#print axioms PhaseTwo.Toral.substitution_degree_away
#check @PhaseTwo.Toral.comparison_degree
#print axioms PhaseTwo.Toral.comparison_degree
#check @PhaseTwo.Toral.lift_away
#print axioms PhaseTwo.Toral.lift_away
#check @PhaseTwo.Toral.graph_agrees
#print axioms PhaseTwo.Toral.graph_agrees
#check @PhaseTwo.Toral.graph_lift
#print axioms PhaseTwo.Toral.graph_lift
#check @PhaseTwo.Toral.comparison_invariants
#print axioms PhaseTwo.Toral.comparison_invariants
