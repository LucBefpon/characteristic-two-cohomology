import PhaseTwo.ACArcs
import PhaseTwo.ACPull
import PhaseTwo.ACChart
import PhaseTwo.ACContraction
import PhaseTwo.ACRankOne
import PhaseTwo.ACRootPower
import PhaseTwo.ACPowerPath
import PhaseTwo.ACDegree
import PhaseTwo.ACWidth
import PhaseTwo.ACArcPower
import PhaseTwo.ACMinor
import PhaseTwo.ACDetection
import PhaseTwo.ACSimple
import PhaseTwo.ACSaturation
import PhaseTwo.ACWeights
import PhaseTwo.ACCrown
import PhaseTwo.ACMarkers
import PhaseTwo.ACPropagation
import PhaseTwo.ACIso
import PhaseTwo.ACHighest
import PhaseTwo.ACParity
import PhaseTwo.ACPivot
import PhaseTwo.ACConverse
import PhaseTwo.ACDiagram
import PhaseTwo.ACChain
import PhaseTwo.ACQuotient
import PhaseTwo.ACEtale
import PhaseTwo.ACTorus
import PhaseTwo.ACKernel
import PhaseTwo.ACCriterion
import PhaseTwo.ACWord
import PhaseTwo.ACSystem
import PhaseTwo.ACLift
import PhaseTwo.ACQuartic
import PhaseTwo.ACWordPower
import PhaseTwo.ACShear
import PhaseTwo.ACSmall
import PhaseTwo.ACExtreme
import PhaseTwo.ACLine
import PhaseTwo.ACString
import PhaseTwo.ACReciprocal
import PhaseTwo.ACInduction
import PhaseTwo.ACOuter
import PhaseTwo.ACCorner
import PhaseTwo.ACFieldColumn
import PhaseTwo.ACGenerators
import PhaseTwo.ACAdDetect
import PhaseTwo.ACVisible
import PhaseTwo.ACProfiles
import PhaseTwo.ACSpinTable
import PhaseTwo.ACPieces
import PhaseTwo.ACPieceRules
import PhaseTwo.ACFoldColumns
import PhaseTwo.ACSpinOrbit
import PhaseTwo.ACHexagon
import PhaseTwo.ACMiddle
import PhaseTwo.ACHexTable
import PhaseTwo.ACNoJet
import PhaseTwo.ACSix
import PhaseTwo.ACHexColumn
import PhaseTwo.ACSmallTest

open CharTwo.PhaseTwo.AC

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
#check @CharTwo.PhaseTwo.AC.denominators
#print axioms CharTwo.PhaseTwo.AC.denominators
#check @CharTwo.PhaseTwo.AC.localRange
#print axioms CharTwo.PhaseTwo.AC.localRange
#check @CharTwo.PhaseTwo.AC.mem_range_of_local
#print axioms CharTwo.PhaseTwo.AC.mem_range_of_local
#check @CharTwo.PhaseTwo.AC.PowerTest
#print axioms CharTwo.PhaseTwo.AC.PowerTest
#check @CharTwo.PhaseTwo.AC.PowerTest.regular
#print axioms CharTwo.PhaseTwo.AC.PowerTest.regular
#check @CharTwo.PhaseTwo.AC.PowerTest.local
#print axioms CharTwo.PhaseTwo.AC.PowerTest.local
#check @CharTwo.PhaseTwo.AC.PowerSpanning
#print axioms CharTwo.PhaseTwo.AC.PowerSpanning
#check @CharTwo.PhaseTwo.AC.PowerSpanning.iso
#print axioms CharTwo.PhaseTwo.AC.PowerSpanning.iso
#check @CharTwo.PhaseTwo.AC.contract_normalizes
#print axioms CharTwo.PhaseTwo.AC.contract_normalizes
#check @CharTwo.PhaseTwo.AC.commute_parameter
#print axioms CharTwo.PhaseTwo.AC.commute_parameter
#check @CharTwo.PhaseTwo.AC.simple_face
#print axioms CharTwo.PhaseTwo.AC.simple_face
#check @CharTwo.PhaseTwo.AC.lower_retract
#print axioms CharTwo.PhaseTwo.AC.lower_retract
#check @CharTwo.PhaseTwo.AC.contract_value
#print axioms CharTwo.PhaseTwo.AC.contract_value
#check @CharTwo.PhaseTwo.AC.minor_upper
#print axioms CharTwo.PhaseTwo.AC.minor_upper
#check @CharTwo.PhaseTwo.AC.minor_lower
#print axioms CharTwo.PhaseTwo.AC.minor_lower
#check @CharTwo.PhaseTwo.AC.minor_torus
#print axioms CharTwo.PhaseTwo.AC.minor_torus
#check @CharTwo.PhaseTwo.AC.minor_torus_left
#print axioms CharTwo.PhaseTwo.AC.minor_torus_left
#check @CharTwo.PhaseTwo.AC.minor_conj
#print axioms CharTwo.PhaseTwo.AC.minor_conj
#check @CharTwo.PhaseTwo.AC.minor_reflected
#print axioms CharTwo.PhaseTwo.AC.minor_reflected
#check @CharTwo.PhaseTwo.AC.minor_rank_one
#print axioms CharTwo.PhaseTwo.AC.minor_rank_one
#check @CharTwo.PhaseTwo.AC.minor_simple_cell
#print axioms CharTwo.PhaseTwo.AC.minor_simple_cell
#check @CharTwo.PhaseTwo.AC.first_mul
#print axioms CharTwo.PhaseTwo.AC.first_mul
#check @CharTwo.PhaseTwo.AC.first_odd
#print axioms CharTwo.PhaseTwo.AC.first_odd
#check @CharTwo.PhaseTwo.AC.first_scaled
#print axioms CharTwo.PhaseTwo.AC.first_scaled
#check @CharTwo.PhaseTwo.AC.RootPower
#print axioms CharTwo.PhaseTwo.AC.RootPower
#check @CharTwo.PhaseTwo.AC.rootPower_constant
#print axioms CharTwo.PhaseTwo.AC.rootPower_constant
#check @CharTwo.PhaseTwo.AC.minor_lower_power
#print axioms CharTwo.PhaseTwo.AC.minor_lower_power
#check @CharTwo.PhaseTwo.AC.minor_upper_power
#print axioms CharTwo.PhaseTwo.AC.minor_upper_power
#check @CharTwo.PhaseTwo.AC.polynomial_power
#print axioms CharTwo.PhaseTwo.AC.polynomial_power
#check @CharTwo.PhaseTwo.AC.shift_nonzero
#print axioms CharTwo.PhaseTwo.AC.shift_nonzero
#check @CharTwo.PhaseTwo.AC.shift
#print axioms CharTwo.PhaseTwo.AC.shift
#check @CharTwo.PhaseTwo.AC.shift_eval
#print axioms CharTwo.PhaseTwo.AC.shift_eval
#check @CharTwo.PhaseTwo.AC.PowerPath
#print axioms CharTwo.PhaseTwo.AC.PowerPath
#check @CharTwo.PhaseTwo.AC.PowerPath.step
#print axioms CharTwo.PhaseTwo.AC.PowerPath.step
#check @CharTwo.PhaseTwo.AC.PowerPath.torus
#print axioms CharTwo.PhaseTwo.AC.PowerPath.torus
#check @CharTwo.PhaseTwo.AC.preserving
#print axioms CharTwo.PhaseTwo.AC.preserving
#check @CharTwo.PhaseTwo.AC.preserving_root
#print axioms CharTwo.PhaseTwo.AC.preserving_root
#check @CharTwo.PhaseTwo.AC.preserving_torus
#print axioms CharTwo.PhaseTwo.AC.preserving_torus
#check @CharTwo.PhaseTwo.AC.Multiplicity
#print axioms CharTwo.PhaseTwo.AC.Multiplicity
#check @CharTwo.PhaseTwo.AC.minor_power_path
#print axioms CharTwo.PhaseTwo.AC.minor_power_path
#check @CharTwo.PhaseTwo.AC.incident_cascade
#print axioms CharTwo.PhaseTwo.AC.incident_cascade
#check @CharTwo.PhaseTwo.AC.degree_positive_root
#print axioms CharTwo.PhaseTwo.AC.degree_positive_root
#check @CharTwo.PhaseTwo.AC.positive_orbit
#print axioms CharTwo.PhaseTwo.AC.positive_orbit
#check @CharTwo.PhaseTwo.AC.EtaWeight
#print axioms CharTwo.PhaseTwo.AC.EtaWeight
#check @CharTwo.PhaseTwo.AC.EtaWeight.inv
#print axioms CharTwo.PhaseTwo.AC.EtaWeight.inv
#check @CharTwo.PhaseTwo.AC.EtaWeight.reverse
#print axioms CharTwo.PhaseTwo.AC.EtaWeight.reverse
#check @CharTwo.PhaseTwo.AC.eta_upper_bound
#print axioms CharTwo.PhaseTwo.AC.eta_upper_bound
#check @CharTwo.PhaseTwo.AC.eta_bounds
#print axioms CharTwo.PhaseTwo.AC.eta_bounds
#check @CharTwo.PhaseTwo.AC.reciprocal_orbit
#print axioms CharTwo.PhaseTwo.AC.reciprocal_orbit
#check @CharTwo.PhaseTwo.AC.weight_width
#print axioms CharTwo.PhaseTwo.AC.weight_width
#check @CharTwo.PhaseTwo.AC.induced_width
#print axioms CharTwo.PhaseTwo.AC.induced_width
#check @CharTwo.PhaseTwo.AC.minor_width
#print axioms CharTwo.PhaseTwo.AC.minor_width
#check @CharTwo.PhaseTwo.AC.odd_line
#print axioms CharTwo.PhaseTwo.AC.odd_line
#check @CharTwo.PhaseTwo.AC.dense_cancel
#print axioms CharTwo.PhaseTwo.AC.dense_cancel
#check @CharTwo.PhaseTwo.AC.shift_const
#print axioms CharTwo.PhaseTwo.AC.shift_const
#check @CharTwo.PhaseTwo.AC.shift_jet
#print axioms CharTwo.PhaseTwo.AC.shift_jet
#check @CharTwo.PhaseTwo.AC.shift_point
#print axioms CharTwo.PhaseTwo.AC.shift_point
#check @CharTwo.PhaseTwo.AC.arc_power_of_width
#print axioms CharTwo.PhaseTwo.AC.arc_power_of_width
#check @CharTwo.PhaseTwo.AC.Natural
#print axioms CharTwo.PhaseTwo.AC.Natural
#check @CharTwo.PhaseTwo.AC.minor_arc_power
#print axioms CharTwo.PhaseTwo.AC.minor_arc_power
#check @CharTwo.PhaseTwo.AC.lower_reference
#print axioms CharTwo.PhaseTwo.AC.lower_reference
#check @CharTwo.PhaseTwo.AC.extend_power
#print axioms CharTwo.PhaseTwo.AC.extend_power
#check @CharTwo.PhaseTwo.AC.minor_line_power
#print axioms CharTwo.PhaseTwo.AC.minor_line_power
#check @CharTwo.PhaseTwo.AC.minor_power_test
#print axioms CharTwo.PhaseTwo.AC.minor_power_test
#check @CharTwo.PhaseTwo.AC.kill_minor
#print axioms CharTwo.PhaseTwo.AC.kill_minor
#check @CharTwo.PhaseTwo.AC.annihilator
#print axioms CharTwo.PhaseTwo.AC.annihilator
#check @CharTwo.PhaseTwo.AC.annihilator_invariant
#print axioms CharTwo.PhaseTwo.AC.annihilator_invariant
#check @CharTwo.PhaseTwo.AC.annihilator_weight
#print axioms CharTwo.PhaseTwo.AC.annihilator_weight
#check @CharTwo.PhaseTwo.AC.annihilator_toral
#print axioms CharTwo.PhaseTwo.AC.annihilator_toral
#check @CharTwo.PhaseTwo.AC.OddCoroots
#print axioms CharTwo.PhaseTwo.AC.OddCoroots
#check @CharTwo.PhaseTwo.AC.ToralTest
#print axioms CharTwo.PhaseTwo.AC.ToralTest
#check @CharTwo.PhaseTwo.AC.annihilator_torus_zero
#print axioms CharTwo.PhaseTwo.AC.annihilator_torus_zero
#check @CharTwo.PhaseTwo.AC.annihilator_pair
#print axioms CharTwo.PhaseTwo.AC.annihilator_pair
#check @CharTwo.PhaseTwo.AC.annihilator_root
#print axioms CharTwo.PhaseTwo.AC.annihilator_root
#check @CharTwo.PhaseTwo.AC.annihilator_zero
#print axioms CharTwo.PhaseTwo.AC.annihilator_zero
#check @CharTwo.PhaseTwo.AC.iso_of_toral_test
#print axioms CharTwo.PhaseTwo.AC.iso_of_toral_test
#check @CharTwo.PhaseTwo.AC.Node
#print axioms CharTwo.PhaseTwo.AC.Node
#check @CharTwo.PhaseTwo.AC.cartan
#print axioms CharTwo.PhaseTwo.AC.cartan
#check @CharTwo.PhaseTwo.AC.rootSum
#print axioms CharTwo.PhaseTwo.AC.rootSum
#check @CharTwo.PhaseTwo.AC.coSum
#print axioms CharTwo.PhaseTwo.AC.coSum
#check @CharTwo.PhaseTwo.AC.node_root
#print axioms CharTwo.PhaseTwo.AC.node_root
#check @CharTwo.PhaseTwo.AC.cartan_diag
#print axioms CharTwo.PhaseTwo.AC.cartan_diag
#check @CharTwo.PhaseTwo.AC.cartan_other
#print axioms CharTwo.PhaseTwo.AC.cartan_other
#check @CharTwo.PhaseTwo.AC.cartan_zero
#print axioms CharTwo.PhaseTwo.AC.cartan_zero
#check @CharTwo.PhaseTwo.AC.pair_ext
#print axioms CharTwo.PhaseTwo.AC.pair_ext
#check @CharTwo.PhaseTwo.AC.pair_coSum
#print axioms CharTwo.PhaseTwo.AC.pair_coSum
#check @CharTwo.PhaseTwo.AC.coSum_add
#print axioms CharTwo.PhaseTwo.AC.coSum_add
#check @CharTwo.PhaseTwo.AC.coSum_sub
#print axioms CharTwo.PhaseTwo.AC.coSum_sub
#check @CharTwo.PhaseTwo.AC.coSum_smul
#print axioms CharTwo.PhaseTwo.AC.coSum_smul
#check @CharTwo.PhaseTwo.AC.coSum_single
#print axioms CharTwo.PhaseTwo.AC.coSum_single
#check @CharTwo.PhaseTwo.AC.rootSum_single
#print axioms CharTwo.PhaseTwo.AC.rootSum_single
#check @CharTwo.PhaseTwo.AC.rootSum_eq_zero
#print axioms CharTwo.PhaseTwo.AC.rootSum_eq_zero
#check @CharTwo.PhaseTwo.AC.cartan_nondegenerate
#print axioms CharTwo.PhaseTwo.AC.cartan_nondegenerate
#check @CharTwo.PhaseTwo.AC.coSum_injective
#print axioms CharTwo.PhaseTwo.AC.coSum_injective
#check @CharTwo.PhaseTwo.AC.coroot_reflection
#print axioms CharTwo.PhaseTwo.AC.coroot_reflection
#check @CharTwo.PhaseTwo.AC.root_coords
#print axioms CharTwo.PhaseTwo.AC.root_coords
#check @CharTwo.PhaseTwo.AC.SimpleIndependent
#print axioms CharTwo.PhaseTwo.AC.SimpleIndependent
#check @CharTwo.PhaseTwo.AC.SimpleSaturated
#print axioms CharTwo.PhaseTwo.AC.SimpleSaturated
#check @CharTwo.PhaseTwo.AC.opp
#print axioms CharTwo.PhaseTwo.AC.opp
#check @CharTwo.PhaseTwo.AC.opp_involutive
#print axioms CharTwo.PhaseTwo.AC.opp_involutive
#check @CharTwo.PhaseTwo.AC.dual_node
#print axioms CharTwo.PhaseTwo.AC.dual_node
#check @CharTwo.PhaseTwo.AC.dual_coSum
#print axioms CharTwo.PhaseTwo.AC.dual_coSum
#check @CharTwo.PhaseTwo.AC.cascade_coSum
#print axioms CharTwo.PhaseTwo.AC.cascade_coSum
#check @CharTwo.PhaseTwo.AC.sub_dual_cascade
#print axioms CharTwo.PhaseTwo.AC.sub_dual_cascade
#check @CharTwo.PhaseTwo.AC.saturated
#print axioms CharTwo.PhaseTwo.AC.saturated
#check @CharTwo.PhaseTwo.AC.coSum_reduce
#print axioms CharTwo.PhaseTwo.AC.coSum_reduce
#check @CharTwo.PhaseTwo.AC.independent_of_saturated
#print axioms CharTwo.PhaseTwo.AC.independent_of_saturated
#check @CharTwo.PhaseTwo.AC.OddWeights
#print axioms CharTwo.PhaseTwo.AC.OddWeights
#check @CharTwo.PhaseTwo.AC.lifted_rows
#print axioms CharTwo.PhaseTwo.AC.lifted_rows
#check @CharTwo.PhaseTwo.AC.oddWeights_of_independent
#print axioms CharTwo.PhaseTwo.AC.oddWeights_of_independent
#check @CharTwo.PhaseTwo.AC.OddWeights.saturated
#print axioms CharTwo.PhaseTwo.AC.OddWeights.saturated
#check @CharTwo.PhaseTwo.AC.oddWeights_iff_independent
#print axioms CharTwo.PhaseTwo.AC.oddWeights_iff_independent
#check @CharTwo.PhaseTwo.AC.oddWeights_iff_saturated
#print axioms CharTwo.PhaseTwo.AC.oddWeights_iff_saturated
#check @CharTwo.PhaseTwo.AC.OddWeights.pair_sum
#print axioms CharTwo.PhaseTwo.AC.OddWeights.pair_sum
#check @CharTwo.PhaseTwo.AC.OddWeights.pair_coSum
#print axioms CharTwo.PhaseTwo.AC.OddWeights.pair_coSum
#check @CharTwo.PhaseTwo.AC.OddWeights.oddCoroots
#print axioms CharTwo.PhaseTwo.AC.OddWeights.oddCoroots
#check @CharTwo.PhaseTwo.AC.Crown
#print axioms CharTwo.PhaseTwo.AC.Crown
#check @CharTwo.PhaseTwo.AC.Crown.out
#print axioms CharTwo.PhaseTwo.AC.Crown.out
#check @CharTwo.PhaseTwo.AC.Crown.back
#print axioms CharTwo.PhaseTwo.AC.Crown.back
#check @CharTwo.PhaseTwo.AC.off
#print axioms CharTwo.PhaseTwo.AC.off
#check @CharTwo.PhaseTwo.AC.rootSum_injective
#print axioms CharTwo.PhaseTwo.AC.rootSum_injective
#check @CharTwo.PhaseTwo.AC.closure_coords
#print axioms CharTwo.PhaseTwo.AC.closure_coords
#check @CharTwo.PhaseTwo.AC.crown_cover
#print axioms CharTwo.PhaseTwo.AC.crown_cover
#check @CharTwo.PhaseTwo.AC.Crown.mem
#print axioms CharTwo.PhaseTwo.AC.Crown.mem
#check @CharTwo.PhaseTwo.AC.Crown.out_nonneg
#print axioms CharTwo.PhaseTwo.AC.Crown.out_nonneg
#check @CharTwo.PhaseTwo.AC.Crown.back_pos
#print axioms CharTwo.PhaseTwo.AC.Crown.back_pos
#check @CharTwo.PhaseTwo.AC.Crown.back_nonneg
#print axioms CharTwo.PhaseTwo.AC.Crown.back_nonneg
#check @CharTwo.PhaseTwo.AC.Crown.back_sum
#print axioms CharTwo.PhaseTwo.AC.Crown.back_sum
#check @CharTwo.PhaseTwo.AC.off_diag
#print axioms CharTwo.PhaseTwo.AC.off_diag
#check @CharTwo.PhaseTwo.AC.off_nonneg
#print axioms CharTwo.PhaseTwo.AC.off_nonneg
#check @CharTwo.PhaseTwo.AC.off_zero
#print axioms CharTwo.PhaseTwo.AC.off_zero
#check @CharTwo.PhaseTwo.AC.off_pos
#print axioms CharTwo.PhaseTwo.AC.off_pos
#check @CharTwo.PhaseTwo.AC.off_entry
#print axioms CharTwo.PhaseTwo.AC.off_entry
#check @CharTwo.PhaseTwo.AC.row_pair
#print axioms CharTwo.PhaseTwo.AC.row_pair
#check @CharTwo.PhaseTwo.AC.Crown.row
#print axioms CharTwo.PhaseTwo.AC.Crown.row
#check @CharTwo.PhaseTwo.AC.Crown.entry_le
#print axioms CharTwo.PhaseTwo.AC.Crown.entry_le
#check @CharTwo.PhaseTwo.AC.Crown.closed
#print axioms CharTwo.PhaseTwo.AC.Crown.closed
#check @CharTwo.PhaseTwo.AC.Crown.marked
#print axioms CharTwo.PhaseTwo.AC.Crown.marked
#check @CharTwo.PhaseTwo.AC.anti_even
#print axioms CharTwo.PhaseTwo.AC.anti_even
#check @CharTwo.PhaseTwo.AC.Crown.opp_back
#print axioms CharTwo.PhaseTwo.AC.Crown.opp_back
#check @CharTwo.PhaseTwo.AC.Crown.mark_one
#print axioms CharTwo.PhaseTwo.AC.Crown.mark_one
#check @CharTwo.PhaseTwo.AC.Crown.no_other
#print axioms CharTwo.PhaseTwo.AC.Crown.no_other
#check @CharTwo.PhaseTwo.AC.Crown.natural
#print axioms CharTwo.PhaseTwo.AC.Crown.natural
#check @CharTwo.PhaseTwo.AC.Crown.induction
#print axioms CharTwo.PhaseTwo.AC.Crown.induction
#check @CharTwo.PhaseTwo.AC.Crown.all_one
#print axioms CharTwo.PhaseTwo.AC.Crown.all_one
#check @CharTwo.PhaseTwo.AC.RowBound
#print axioms CharTwo.PhaseTwo.AC.RowBound
#check @CharTwo.PhaseTwo.AC.rowBound
#print axioms CharTwo.PhaseTwo.AC.rowBound
#check @CharTwo.PhaseTwo.AC.Kills
#print axioms CharTwo.PhaseTwo.AC.Kills
#check @CharTwo.PhaseTwo.AC.Vanishing
#print axioms CharTwo.PhaseTwo.AC.Vanishing
#check @CharTwo.PhaseTwo.AC.Kills.value
#print axioms CharTwo.PhaseTwo.AC.Kills.value
#check @CharTwo.PhaseTwo.AC.Kills.reflect
#print axioms CharTwo.PhaseTwo.AC.Kills.reflect
#check @CharTwo.PhaseTwo.AC.odd_one
#print axioms CharTwo.PhaseTwo.AC.odd_one
#check @CharTwo.PhaseTwo.AC.Vanishing.central
#print axioms CharTwo.PhaseTwo.AC.Vanishing.central
#check @CharTwo.PhaseTwo.AC.Vanishing.expansion
#print axioms CharTwo.PhaseTwo.AC.Vanishing.expansion
#check @CharTwo.PhaseTwo.AC.Vanishing.advance
#print axioms CharTwo.PhaseTwo.AC.Vanishing.advance
#check @CharTwo.PhaseTwo.AC.toralTest
#print axioms CharTwo.PhaseTwo.AC.toralTest
#check @CharTwo.PhaseTwo.AC.iso_of_independent
#print axioms CharTwo.PhaseTwo.AC.iso_of_independent
#check @CharTwo.PhaseTwo.AC.Supported
#print axioms CharTwo.PhaseTwo.AC.Supported
#check @CharTwo.PhaseTwo.AC.HighestCoords
#print axioms CharTwo.PhaseTwo.AC.HighestCoords
#check @CharTwo.PhaseTwo.AC.supported_full
#print axioms CharTwo.PhaseTwo.AC.supported_full
#check @CharTwo.PhaseTwo.AC.Supported.perp
#print axioms CharTwo.PhaseTwo.AC.Supported.perp
#check @CharTwo.PhaseTwo.AC.height_max_dominant
#print axioms CharTwo.PhaseTwo.AC.height_max_dominant
#check @CharTwo.PhaseTwo.AC.highest_longest
#print axioms CharTwo.PhaseTwo.AC.highest_longest
#check @CharTwo.PhaseTwo.AC.HighestCoords.nodes
#print axioms CharTwo.PhaseTwo.AC.HighestCoords.nodes
#check @CharTwo.PhaseTwo.AC.HighestCoords.mem
#print axioms CharTwo.PhaseTwo.AC.HighestCoords.mem
#check @CharTwo.PhaseTwo.AC.HighestCoords.comem
#print axioms CharTwo.PhaseTwo.AC.HighestCoords.comem
#check @CharTwo.PhaseTwo.AC.HighestCoords.active
#print axioms CharTwo.PhaseTwo.AC.HighestCoords.active
#check @CharTwo.PhaseTwo.AC.HighestCoords.connected
#print axioms CharTwo.PhaseTwo.AC.HighestCoords.connected
#check @CharTwo.PhaseTwo.AC.HighestCoords.longest
#print axioms CharTwo.PhaseTwo.AC.HighestCoords.longest
#check @CharTwo.PhaseTwo.AC.even_symmetric_sum
#print axioms CharTwo.PhaseTwo.AC.even_symmetric_sum
#check @CharTwo.PhaseTwo.AC.deficit
#print axioms CharTwo.PhaseTwo.AC.deficit
#check @CharTwo.PhaseTwo.AC.deficit_nonneg
#print axioms CharTwo.PhaseTwo.AC.deficit_nonneg
#check @CharTwo.PhaseTwo.AC.entry_bound
#print axioms CharTwo.PhaseTwo.AC.entry_bound
#check @CharTwo.PhaseTwo.AC.off_length
#print axioms CharTwo.PhaseTwo.AC.off_length
#check @CharTwo.PhaseTwo.AC.off_equal
#print axioms CharTwo.PhaseTwo.AC.off_equal
#check @CharTwo.PhaseTwo.AC.off_even
#print axioms CharTwo.PhaseTwo.AC.off_even
#check @CharTwo.PhaseTwo.AC.even_deficit
#print axioms CharTwo.PhaseTwo.AC.even_deficit
#check @CharTwo.PhaseTwo.AC.HighestCoords.length_coeff
#print axioms CharTwo.PhaseTwo.AC.HighestCoords.length_coeff
#check @CharTwo.PhaseTwo.AC.HighestCoords.one_longest
#print axioms CharTwo.PhaseTwo.AC.HighestCoords.one_longest
#check @CharTwo.PhaseTwo.AC.HighestCoords.back
#print axioms CharTwo.PhaseTwo.AC.HighestCoords.back
#check @CharTwo.PhaseTwo.AC.HighestCoords.back_nonneg
#print axioms CharTwo.PhaseTwo.AC.HighestCoords.back_nonneg
#check @CharTwo.PhaseTwo.AC.HighestCoords.self_sum
#print axioms CharTwo.PhaseTwo.AC.HighestCoords.self_sum
#check @CharTwo.PhaseTwo.AC.HighestCoords.back_eq
#print axioms CharTwo.PhaseTwo.AC.HighestCoords.back_eq
#check @CharTwo.PhaseTwo.AC.HighestCoords.sum_deficit
#print axioms CharTwo.PhaseTwo.AC.HighestCoords.sum_deficit
#check @CharTwo.PhaseTwo.AC.HighestCoords.sum_ne_one
#print axioms CharTwo.PhaseTwo.AC.HighestCoords.sum_ne_one
#check @CharTwo.PhaseTwo.AC.HighestCoords.pivot
#print axioms CharTwo.PhaseTwo.AC.HighestCoords.pivot
#check @CharTwo.PhaseTwo.AC.odd_pivot
#print axioms CharTwo.PhaseTwo.AC.odd_pivot
#check @CharTwo.PhaseTwo.AC.reducePair
#print axioms CharTwo.PhaseTwo.AC.reducePair
#check @CharTwo.PhaseTwo.AC.reducePair_apply
#print axioms CharTwo.PhaseTwo.AC.reducePair_apply
#check @CharTwo.PhaseTwo.AC.cascade_independent
#print axioms CharTwo.PhaseTwo.AC.cascade_independent
#check @CharTwo.PhaseTwo.AC.independent_iff_rowBound_saturated
#print axioms CharTwo.PhaseTwo.AC.independent_iff_rowBound_saturated
#check @CharTwo.PhaseTwo.AC.independent_iff_cartan
#print axioms CharTwo.PhaseTwo.AC.independent_iff_cartan
#check @CharTwo.PhaseTwo.AC.CartanChain
#print axioms CharTwo.PhaseTwo.AC.CartanChain
#check @CharTwo.PhaseTwo.AC.ClosedIn
#print axioms CharTwo.PhaseTwo.AC.ClosedIn
#check @CharTwo.PhaseTwo.AC.TypeAC
#print axioms CharTwo.PhaseTwo.AC.TypeAC
#check @CharTwo.PhaseTwo.AC.CartanChain.first
#print axioms CharTwo.PhaseTwo.AC.CartanChain.first
#check @CharTwo.PhaseTwo.AC.CartanChain.low
#print axioms CharTwo.PhaseTwo.AC.CartanChain.low
#check @CharTwo.PhaseTwo.AC.CartanChain.bound
#print axioms CharTwo.PhaseTwo.AC.CartanChain.bound
#check @CharTwo.PhaseTwo.AC.TypeAC.rowBound
#print axioms CharTwo.PhaseTwo.AC.TypeAC.rowBound
#check @CharTwo.PhaseTwo.AC.low_vertex
#print axioms CharTwo.PhaseTwo.AC.low_vertex
#check @CharTwo.PhaseTwo.AC.low_unique
#print axioms CharTwo.PhaseTwo.AC.low_unique
#check @CharTwo.PhaseTwo.AC.next_low
#print axioms CharTwo.PhaseTwo.AC.next_low
#check @CharTwo.PhaseTwo.AC.prepend_chain
#print axioms CharTwo.PhaseTwo.AC.prepend_chain
#check @CharTwo.PhaseTwo.AC.IsBlock
#print axioms CharTwo.PhaseTwo.AC.IsBlock
#check @CharTwo.PhaseTwo.AC.block_from
#print axioms CharTwo.PhaseTwo.AC.block_from
#check @CharTwo.PhaseTwo.AC.block_cover
#print axioms CharTwo.PhaseTwo.AC.block_cover
#check @CharTwo.PhaseTwo.AC.rowBound_iff_typeAC
#print axioms CharTwo.PhaseTwo.AC.rowBound_iff_typeAC
#check @CharTwo.PhaseTwo.AC.restriction
#print axioms CharTwo.PhaseTwo.AC.restriction
#check @CharTwo.PhaseTwo.AC.KernelChars
#print axioms CharTwo.PhaseTwo.AC.KernelChars
#check @CharTwo.PhaseTwo.AC.cartanMatrix
#print axioms CharTwo.PhaseTwo.AC.cartanMatrix
#check @CharTwo.PhaseTwo.AC.det_ne_zero
#print axioms CharTwo.PhaseTwo.AC.det_ne_zero
#check @CharTwo.PhaseTwo.AC.det_smul_mem
#print axioms CharTwo.PhaseTwo.AC.det_smul_mem
#check @CharTwo.PhaseTwo.AC.kernelChars_finite
#print axioms CharTwo.PhaseTwo.AC.kernelChars_finite
#check @CharTwo.PhaseTwo.AC.OddWeights.annihilate
#print axioms CharTwo.PhaseTwo.AC.OddWeights.annihilate
#check @CharTwo.PhaseTwo.AC.kernelChars_lift
#print axioms CharTwo.PhaseTwo.AC.kernelChars_lift
#check @CharTwo.PhaseTwo.AC.odd_card_of_annihilator
#print axioms CharTwo.PhaseTwo.AC.odd_card_of_annihilator
#check @CharTwo.PhaseTwo.AC.kernelChars_odd_iff
#print axioms CharTwo.PhaseTwo.AC.kernelChars_odd_iff
#check @CharTwo.PhaseTwo.AC.independent_iff_typeAC_odd
#print axioms CharTwo.PhaseTwo.AC.independent_iff_typeAC_odd
#check @CharTwo.PhaseTwo.AC.SplitFiniteEtale
#print axioms CharTwo.PhaseTwo.AC.SplitFiniteEtale
#check @CharTwo.PhaseTwo.AC.finiteEtale_of_reduced
#print axioms CharTwo.PhaseTwo.AC.finiteEtale_of_reduced
#check @CharTwo.PhaseTwo.AC.SplitFiniteEtale.reduced
#print axioms CharTwo.PhaseTwo.AC.SplitFiniteEtale.reduced
#check @CharTwo.PhaseTwo.AC.odd_double_injective
#print axioms CharTwo.PhaseTwo.AC.odd_double_injective
#check @CharTwo.PhaseTwo.AC.square_coeff
#print axioms CharTwo.PhaseTwo.AC.square_coeff
#check @CharTwo.PhaseTwo.AC.reduced_diagonalizable
#print axioms CharTwo.PhaseTwo.AC.reduced_diagonalizable
#check @CharTwo.PhaseTwo.AC.odd_of_reduced_diagonalizable
#print axioms CharTwo.PhaseTwo.AC.odd_of_reduced_diagonalizable
#check @CharTwo.PhaseTwo.AC.diagonalizable_etale_iff
#print axioms CharTwo.PhaseTwo.AC.diagonalizable_etale_iff
#check @CharTwo.PhaseTwo.AC.KernelAlgebra
#print axioms CharTwo.PhaseTwo.AC.KernelAlgebra
#check @CharTwo.PhaseTwo.AC.kernel_etale_iff
#print axioms CharTwo.PhaseTwo.AC.kernel_etale_iff
#check @CharTwo.PhaseTwo.AC.corootProduct
#print axioms CharTwo.PhaseTwo.AC.corootProduct
#check @CharTwo.PhaseTwo.AC.monomials
#print axioms CharTwo.PhaseTwo.AC.monomials
#check @CharTwo.PhaseTwo.AC.monomials_single
#print axioms CharTwo.PhaseTwo.AC.monomials_single
#check @CharTwo.PhaseTwo.AC.free_basis
#print axioms CharTwo.PhaseTwo.AC.free_basis
#check @CharTwo.PhaseTwo.AC.pairing_single
#print axioms CharTwo.PhaseTwo.AC.pairing_single
#check @CharTwo.PhaseTwo.AC.corootProduct_eval
#print axioms CharTwo.PhaseTwo.AC.corootProduct_eval
#check @CharTwo.PhaseTwo.AC.corootProduct_one
#print axioms CharTwo.PhaseTwo.AC.corootProduct_one
#check @CharTwo.PhaseTwo.AC.scTorusMap
#print axioms CharTwo.PhaseTwo.AC.scTorusMap
#check @CharTwo.PhaseTwo.AC.scTorusMap_natural
#print axioms CharTwo.PhaseTwo.AC.scTorusMap_natural
#check @CharTwo.PhaseTwo.AC.scTorusMap_one
#print axioms CharTwo.PhaseTwo.AC.scTorusMap_one
#check @CharTwo.PhaseTwo.AC.charPoints
#print axioms CharTwo.PhaseTwo.AC.charPoints
#check @CharTwo.PhaseTwo.AC.charPoints_apply
#print axioms CharTwo.PhaseTwo.AC.charPoints_apply
#check @CharTwo.PhaseTwo.AC.kernelCoordinates
#print axioms CharTwo.PhaseTwo.AC.kernelCoordinates
#check @CharTwo.PhaseTwo.AC.kernelCoordinates_eval
#print axioms CharTwo.PhaseTwo.AC.kernelCoordinates_eval
#check @CharTwo.PhaseTwo.AC.kernelCoordinates_mem
#print axioms CharTwo.PhaseTwo.AC.kernelCoordinates_mem
#check @CharTwo.PhaseTwo.AC.kernelFun
#print axioms CharTwo.PhaseTwo.AC.kernelFun
#check @CharTwo.PhaseTwo.AC.kernelFun_bijective
#print axioms CharTwo.PhaseTwo.AC.kernelFun_bijective
#check @CharTwo.PhaseTwo.AC.kernelFun_natural
#print axioms CharTwo.PhaseTwo.AC.kernelFun_natural
#check @CharTwo.PhaseTwo.AC.RepresentsKernel
#print axioms CharTwo.PhaseTwo.AC.RepresentsKernel
#check @CharTwo.PhaseTwo.AC.EtaleDerivedCover
#print axioms CharTwo.PhaseTwo.AC.EtaleDerivedCover
#check @CharTwo.PhaseTwo.AC.TypeACEtaleCover
#print axioms CharTwo.PhaseTwo.AC.TypeACEtaleCover
#check @CharTwo.PhaseTwo.AC.kernelRepresentation
#print axioms CharTwo.PhaseTwo.AC.kernelRepresentation
#check @CharTwo.PhaseTwo.AC.RepresentsKernel.transport
#print axioms CharTwo.PhaseTwo.AC.RepresentsKernel.transport
#check @CharTwo.PhaseTwo.AC.RepresentsKernel.unique
#print axioms CharTwo.PhaseTwo.AC.RepresentsKernel.unique
#check @CharTwo.PhaseTwo.AC.RepresentsKernel.etale_iff
#print axioms CharTwo.PhaseTwo.AC.RepresentsKernel.etale_iff
#check @CharTwo.PhaseTwo.AC.etale_iff_odd
#print axioms CharTwo.PhaseTwo.AC.etale_iff_odd
#check @CharTwo.PhaseTwo.AC.etale_iff_saturated
#print axioms CharTwo.PhaseTwo.AC.etale_iff_saturated
#check @CharTwo.PhaseTwo.AC.independent_iff_typeACEtaleCover
#print axioms CharTwo.PhaseTwo.AC.independent_iff_typeACEtaleCover
#check @CharTwo.PhaseTwo.AC.iso_of_typeACEtaleCover
#print axioms CharTwo.PhaseTwo.AC.iso_of_typeACEtaleCover
#check @CharTwo.PhaseTwo.AC.first_four
#print axioms CharTwo.PhaseTwo.AC.first_four
#check @CharTwo.PhaseTwo.AC.Letter
#print axioms CharTwo.PhaseTwo.AC.Letter
#check @CharTwo.PhaseTwo.AC.Vec
#print axioms CharTwo.PhaseTwo.AC.Vec
#check @CharTwo.PhaseTwo.AC.Word
#print axioms CharTwo.PhaseTwo.AC.Word
#check @CharTwo.PhaseTwo.AC.form
#print axioms CharTwo.PhaseTwo.AC.form
#check @CharTwo.PhaseTwo.AC.lastVector
#print axioms CharTwo.PhaseTwo.AC.lastVector
#check @CharTwo.PhaseTwo.AC.Letter.act
#print axioms CharTwo.PhaseTwo.AC.Letter.act
#check @CharTwo.PhaseTwo.AC.play
#print axioms CharTwo.PhaseTwo.AC.play
#check @CharTwo.PhaseTwo.AC.mapWord
#print axioms CharTwo.PhaseTwo.AC.mapWord
#check @CharTwo.PhaseTwo.AC.testColumn
#print axioms CharTwo.PhaseTwo.AC.testColumn
#check @CharTwo.PhaseTwo.AC.play_append
#print axioms CharTwo.PhaseTwo.AC.play_append
#check @CharTwo.PhaseTwo.AC.Letter.form
#print axioms CharTwo.PhaseTwo.AC.Letter.form
#check @CharTwo.PhaseTwo.AC.Generators
#print axioms CharTwo.PhaseTwo.AC.Generators
#check @CharTwo.PhaseTwo.AC.evaluate
#print axioms CharTwo.PhaseTwo.AC.evaluate
#check @CharTwo.PhaseTwo.AC.Generators.Column
#print axioms CharTwo.PhaseTwo.AC.Generators.Column
#check @CharTwo.PhaseTwo.AC.Generators.Fixed
#print axioms CharTwo.PhaseTwo.AC.Generators.Fixed
#check @CharTwo.PhaseTwo.AC.Generators.Detects
#print axioms CharTwo.PhaseTwo.AC.Generators.Detects
#check @CharTwo.PhaseTwo.AC.Generators.Kernel
#print axioms CharTwo.PhaseTwo.AC.Generators.Kernel
#check @CharTwo.PhaseTwo.AC.Generators.product
#print axioms CharTwo.PhaseTwo.AC.Generators.product
#check @CharTwo.PhaseTwo.AC.Generators.product_natural
#print axioms CharTwo.PhaseTwo.AC.Generators.product_natural
#check @CharTwo.PhaseTwo.AC.Generators.Column.product
#print axioms CharTwo.PhaseTwo.AC.Generators.Column.product
#check @CharTwo.PhaseTwo.AC.Generators.Fixed.product
#print axioms CharTwo.PhaseTwo.AC.Generators.Fixed.product
#check @CharTwo.PhaseTwo.AC.Generators.ratio
#print axioms CharTwo.PhaseTwo.AC.Generators.ratio
#check @CharTwo.PhaseTwo.AC.Generators.ratio_natural
#print axioms CharTwo.PhaseTwo.AC.Generators.ratio_natural
#check @CharTwo.PhaseTwo.AC.Generators.Column.ratio
#print axioms CharTwo.PhaseTwo.AC.Generators.Column.ratio
#check @CharTwo.PhaseTwo.AC.Generators.Fixed.ratio
#print axioms CharTwo.PhaseTwo.AC.Generators.Fixed.ratio
#check @CharTwo.PhaseTwo.AC.Generators.ratio_compare
#print axioms CharTwo.PhaseTwo.AC.Generators.ratio_compare
#check @CharTwo.PhaseTwo.AC.Generators.ratio_square
#print axioms CharTwo.PhaseTwo.AC.Generators.ratio_square
#check @CharTwo.PhaseTwo.AC.Generators.Detects.double
#print axioms CharTwo.PhaseTwo.AC.Generators.Detects.double
#check @CharTwo.PhaseTwo.AC.Generators.Detects.powers
#print axioms CharTwo.PhaseTwo.AC.Generators.Detects.powers
#check @CharTwo.PhaseTwo.AC.Generators.Detects.nil
#print axioms CharTwo.PhaseTwo.AC.Generators.Detects.nil
#check @CharTwo.PhaseTwo.AC.atScalar
#print axioms CharTwo.PhaseTwo.AC.atScalar
#check @CharTwo.PhaseTwo.AC.atScalar_apply
#print axioms CharTwo.PhaseTwo.AC.atScalar_apply
#check @CharTwo.PhaseTwo.AC.Generators.Detects.curve
#print axioms CharTwo.PhaseTwo.AC.Generators.Detects.curve
#check @CharTwo.PhaseTwo.AC.SquareExtension
#print axioms CharTwo.PhaseTwo.AC.SquareExtension
#check @CharTwo.PhaseTwo.AC.quartic_extension
#print axioms CharTwo.PhaseTwo.AC.quartic_extension
#check @CharTwo.PhaseTwo.AC.SquareExtension.point_injective
#print axioms CharTwo.PhaseTwo.AC.SquareExtension.point_injective
#check @CharTwo.PhaseTwo.AC.SquareExtension.point
#print axioms CharTwo.PhaseTwo.AC.SquareExtension.point
#check @CharTwo.PhaseTwo.AC.SquareExtension.congruent
#print axioms CharTwo.PhaseTwo.AC.SquareExtension.congruent
#check @CharTwo.PhaseTwo.AC.Generators.Detects.descend
#print axioms CharTwo.PhaseTwo.AC.Generators.Detects.descend
#check @CharTwo.PhaseTwo.AC.Generators.fold
#print axioms CharTwo.PhaseTwo.AC.Generators.fold
#check @CharTwo.PhaseTwo.AC.Generators.fold_map
#print axioms CharTwo.PhaseTwo.AC.Generators.fold_map
#check @CharTwo.PhaseTwo.AC.Generators.fold_zero
#print axioms CharTwo.PhaseTwo.AC.Generators.fold_zero
#check @CharTwo.PhaseTwo.AC.Generators.Detects.square
#print axioms CharTwo.PhaseTwo.AC.Generators.Detects.square
#check @CharTwo.PhaseTwo.AC.Generators.shear
#print axioms CharTwo.PhaseTwo.AC.Generators.shear
#check @CharTwo.PhaseTwo.AC.Generators.Detects.shear_square
#print axioms CharTwo.PhaseTwo.AC.Generators.Detects.shear_square
#check @CharTwo.PhaseTwo.AC.Generators.shear_map
#print axioms CharTwo.PhaseTwo.AC.Generators.shear_map
#check @CharTwo.PhaseTwo.AC.evaluate_one
#print axioms CharTwo.PhaseTwo.AC.evaluate_one
#check @CharTwo.PhaseTwo.AC.evaluate_extend
#print axioms CharTwo.PhaseTwo.AC.evaluate_extend
#check @CharTwo.PhaseTwo.AC.testColumn_map
#print axioms CharTwo.PhaseTwo.AC.testColumn_map
#check @CharTwo.PhaseTwo.AC.shear_relation_map
#print axioms CharTwo.PhaseTwo.AC.shear_relation_map
#check @CharTwo.PhaseTwo.AC.Generators.compare_shear
#print axioms CharTwo.PhaseTwo.AC.Generators.compare_shear
#check @CharTwo.PhaseTwo.AC.Generators.Column.shear_eval
#print axioms CharTwo.PhaseTwo.AC.Generators.Column.shear_eval
#check @CharTwo.PhaseTwo.AC.Generators.Detects.realize
#print axioms CharTwo.PhaseTwo.AC.Generators.Detects.realize
#check @CharTwo.PhaseTwo.AC.Generators.Detects.test
#print axioms CharTwo.PhaseTwo.AC.Generators.Detects.test
#check @CharTwo.PhaseTwo.AC.Generators.Detects.rationalTest
#print axioms CharTwo.PhaseTwo.AC.Generators.Detects.rationalTest
#check @CharTwo.PhaseTwo.AC.SmallDiagram
#print axioms CharTwo.PhaseTwo.AC.SmallDiagram
#check @CharTwo.PhaseTwo.AC.SectionWeight
#print axioms CharTwo.PhaseTwo.AC.SectionWeight
#check @CharTwo.PhaseTwo.AC.Extreme
#print axioms CharTwo.PhaseTwo.AC.Extreme
#check @CharTwo.PhaseTwo.AC.weyl_norm
#print axioms CharTwo.PhaseTwo.AC.weyl_norm
#check @CharTwo.PhaseTwo.AC.SectionWeight.lower
#print axioms CharTwo.PhaseTwo.AC.SectionWeight.lower
#check @CharTwo.PhaseTwo.AC.SectionWeight.bound
#print axioms CharTwo.PhaseTwo.AC.SectionWeight.bound
#check @CharTwo.PhaseTwo.AC.linePoly
#print axioms CharTwo.PhaseTwo.AC.linePoly
#check @CharTwo.PhaseTwo.AC.lineCoeff
#print axioms CharTwo.PhaseTwo.AC.lineCoeff
#check @CharTwo.PhaseTwo.AC.linePoly_eval
#print axioms CharTwo.PhaseTwo.AC.linePoly_eval
#check @CharTwo.PhaseTwo.AC.lineCoeff_eval
#print axioms CharTwo.PhaseTwo.AC.lineCoeff_eval
#check @CharTwo.PhaseTwo.AC.linePoly_zero
#print axioms CharTwo.PhaseTwo.AC.linePoly_zero
#check @CharTwo.PhaseTwo.AC.SectionWeight.line
#print axioms CharTwo.PhaseTwo.AC.SectionWeight.line
#check @CharTwo.PhaseTwo.AC.shift_norm
#print axioms CharTwo.PhaseTwo.AC.shift_norm
#check @CharTwo.PhaseTwo.AC.Truncated
#print axioms CharTwo.PhaseTwo.AC.Truncated
#check @CharTwo.PhaseTwo.AC.SectionWeight.truncate
#print axioms CharTwo.PhaseTwo.AC.SectionWeight.truncate
#check @CharTwo.PhaseTwo.AC.Extreme.plus_bound
#print axioms CharTwo.PhaseTwo.AC.Extreme.plus_bound
#check @CharTwo.PhaseTwo.AC.Extreme.minus_bound
#print axioms CharTwo.PhaseTwo.AC.Extreme.minus_bound
#check @CharTwo.PhaseTwo.AC.action_eval
#print axioms CharTwo.PhaseTwo.AC.action_eval
#check @CharTwo.PhaseTwo.AC.Truncated.coeff
#print axioms CharTwo.PhaseTwo.AC.Truncated.coeff
#check @CharTwo.PhaseTwo.AC.Truncated.constant
#print axioms CharTwo.PhaseTwo.AC.Truncated.constant
#check @CharTwo.PhaseTwo.AC.Truncated.linear
#print axioms CharTwo.PhaseTwo.AC.Truncated.linear
#check @CharTwo.PhaseTwo.AC.Truncated.quadratic
#print axioms CharTwo.PhaseTwo.AC.Truncated.quadratic
#check @CharTwo.PhaseTwo.AC.StringEdge
#print axioms CharTwo.PhaseTwo.AC.StringEdge
#check @CharTwo.PhaseTwo.AC.Neutral
#print axioms CharTwo.PhaseTwo.AC.Neutral
#check @CharTwo.PhaseTwo.AC.SectionWeight.scale
#print axioms CharTwo.PhaseTwo.AC.SectionWeight.scale
#check @CharTwo.PhaseTwo.AC.Extreme.fixed
#print axioms CharTwo.PhaseTwo.AC.Extreme.fixed
#check @CharTwo.PhaseTwo.AC.Extreme.reciprocal
#print axioms CharTwo.PhaseTwo.AC.Extreme.reciprocal
#check @CharTwo.PhaseTwo.AC.extend_action
#print axioms CharTwo.PhaseTwo.AC.extend_action
#check @CharTwo.PhaseTwo.AC.Extreme.reverse
#print axioms CharTwo.PhaseTwo.AC.Extreme.reverse
#check @CharTwo.PhaseTwo.AC.Extreme.step
#print axioms CharTwo.PhaseTwo.AC.Extreme.step
#check @CharTwo.PhaseTwo.AC.rootAt
#print axioms CharTwo.PhaseTwo.AC.rootAt
#check @CharTwo.PhaseTwo.AC.leftPreserves
#print axioms CharTwo.PhaseTwo.AC.leftPreserves
#check @CharTwo.PhaseTwo.AC.leftPreserves_of
#print axioms CharTwo.PhaseTwo.AC.leftPreserves_of
#check @CharTwo.PhaseTwo.AC.by_simple
#print axioms CharTwo.PhaseTwo.AC.by_simple
#check @CharTwo.PhaseTwo.AC.SectionWeight.at_one
#print axioms CharTwo.PhaseTwo.AC.SectionWeight.at_one
#check @CharTwo.PhaseTwo.AC.SectionWeight.neutral_zero
#print axioms CharTwo.PhaseTwo.AC.SectionWeight.neutral_zero
#check @CharTwo.PhaseTwo.AC.principal_extreme
#print axioms CharTwo.PhaseTwo.AC.principal_extreme
#check @CharTwo.PhaseTwo.AC.SpinFrame
#print axioms CharTwo.PhaseTwo.AC.SpinFrame
#check @CharTwo.PhaseTwo.AC.Fundamental
#print axioms CharTwo.PhaseTwo.AC.Fundamental
#check @CharTwo.PhaseTwo.AC.SpinOrder
#print axioms CharTwo.PhaseTwo.AC.SpinOrder
#check @CharTwo.PhaseTwo.AC.SpinWeight
#print axioms CharTwo.PhaseTwo.AC.SpinWeight
#check @CharTwo.PhaseTwo.AC.CentralWeight
#print axioms CharTwo.PhaseTwo.AC.CentralWeight
#check @CharTwo.PhaseTwo.AC.Separates
#print axioms CharTwo.PhaseTwo.AC.Separates
#check @CharTwo.PhaseTwo.AC.SpinData
#print axioms CharTwo.PhaseTwo.AC.SpinData
#check @CharTwo.PhaseTwo.AC.Hexagon
#print axioms CharTwo.PhaseTwo.AC.Hexagon
#check @CharTwo.PhaseTwo.AC.commutes_signed
#print axioms CharTwo.PhaseTwo.AC.commutes_signed
#check @CharTwo.PhaseTwo.AC.commute_at
#print axioms CharTwo.PhaseTwo.AC.commute_at
#check @CharTwo.PhaseTwo.AC.corner
#print axioms CharTwo.PhaseTwo.AC.corner
#check @CharTwo.PhaseTwo.AC.testGeneric
#print axioms CharTwo.PhaseTwo.AC.testGeneric
#check @CharTwo.PhaseTwo.AC.specialize
#print axioms CharTwo.PhaseTwo.AC.specialize
#check @CharTwo.PhaseTwo.AC.specialize_X
#print axioms CharTwo.PhaseTwo.AC.specialize_X
#check @CharTwo.PhaseTwo.AC.specialize_generic
#print axioms CharTwo.PhaseTwo.AC.specialize_generic
#check @CharTwo.PhaseTwo.AC.generic_ext
#print axioms CharTwo.PhaseTwo.AC.generic_ext
#check @CharTwo.PhaseTwo.AC.Letter.eval_map
#print axioms CharTwo.PhaseTwo.AC.Letter.eval_map
#check @CharTwo.PhaseTwo.AC.Generators.FieldColumn
#print axioms CharTwo.PhaseTwo.AC.Generators.FieldColumn
#check @CharTwo.PhaseTwo.AC.Generators.FieldFixed
#print axioms CharTwo.PhaseTwo.AC.Generators.FieldFixed
#check @CharTwo.PhaseTwo.AC.Generators.FieldFixed.fixed
#print axioms CharTwo.PhaseTwo.AC.Generators.FieldFixed.fixed
#check @CharTwo.PhaseTwo.AC.Generators.FieldColumn.column
#print axioms CharTwo.PhaseTwo.AC.Generators.FieldColumn.column
#check @CharTwo.PhaseTwo.AC.rootElement
#print axioms CharTwo.PhaseTwo.AC.rootElement
#check @CharTwo.PhaseTwo.AC.signedElement
#print axioms CharTwo.PhaseTwo.AC.signedElement
#check @CharTwo.PhaseTwo.AC.outerWord
#print axioms CharTwo.PhaseTwo.AC.outerWord
#check @CharTwo.PhaseTwo.AC.rootElement_map
#print axioms CharTwo.PhaseTwo.AC.rootElement_map
#check @CharTwo.PhaseTwo.AC.rootElement_k
#print axioms CharTwo.PhaseTwo.AC.rootElement_k
#check @CharTwo.PhaseTwo.AC.signedElement_map
#print axioms CharTwo.PhaseTwo.AC.signedElement_map
#check @CharTwo.PhaseTwo.AC.outerWord_map
#print axioms CharTwo.PhaseTwo.AC.outerWord_map
#check @CharTwo.PhaseTwo.AC.generators
#print axioms CharTwo.PhaseTwo.AC.generators
#check @CharTwo.PhaseTwo.AC.gen_short_minus
#print axioms CharTwo.PhaseTwo.AC.gen_short_minus
#check @CharTwo.PhaseTwo.AC.gen_short_plus
#print axioms CharTwo.PhaseTwo.AC.gen_short_plus
#check @CharTwo.PhaseTwo.AC.gen_long_minus
#print axioms CharTwo.PhaseTwo.AC.gen_long_minus
#check @CharTwo.PhaseTwo.AC.gen_long_plus
#print axioms CharTwo.PhaseTwo.AC.gen_long_plus
#check @CharTwo.PhaseTwo.AC.act_eval
#print axioms CharTwo.PhaseTwo.AC.act_eval
#check @CharTwo.PhaseTwo.AC.neutral_fixed
#print axioms CharTwo.PhaseTwo.AC.neutral_fixed
#check @CharTwo.PhaseTwo.AC.ChecksTorus
#print axioms CharTwo.PhaseTwo.AC.ChecksTorus
#check @CharTwo.PhaseTwo.AC.ChecksTorus.pair
#print axioms CharTwo.PhaseTwo.AC.ChecksTorus.pair
#check @CharTwo.PhaseTwo.AC.ChecksTorus.root
#print axioms CharTwo.PhaseTwo.AC.ChecksTorus.root
#check @CharTwo.PhaseTwo.AC.ChecksTorus.zero
#print axioms CharTwo.PhaseTwo.AC.ChecksTorus.zero
#check @CharTwo.PhaseTwo.AC.Blind
#print axioms CharTwo.PhaseTwo.AC.Blind
#check @CharTwo.PhaseTwo.AC.Visible
#print axioms CharTwo.PhaseTwo.AC.Visible
#check @CharTwo.PhaseTwo.AC.invisible
#print axioms CharTwo.PhaseTwo.AC.invisible
#check @CharTwo.PhaseTwo.AC.invisible_stable
#print axioms CharTwo.PhaseTwo.AC.invisible_stable
#check @CharTwo.PhaseTwo.AC.invisible_kills
#print axioms CharTwo.PhaseTwo.AC.invisible_kills
#check @CharTwo.PhaseTwo.AC.eval_shiftR
#print axioms CharTwo.PhaseTwo.AC.eval_shiftR
#check @CharTwo.PhaseTwo.AC.Generators.FieldColumn.right
#print axioms CharTwo.PhaseTwo.AC.Generators.FieldColumn.right
#check @CharTwo.PhaseTwo.AC.Generators.FieldFixed.right
#print axioms CharTwo.PhaseTwo.AC.Generators.FieldFixed.right
#check @CharTwo.PhaseTwo.AC.orbit_induction
#print axioms CharTwo.PhaseTwo.AC.orbit_induction
#check @CharTwo.PhaseTwo.AC.ColumnOrbit
#print axioms CharTwo.PhaseTwo.AC.ColumnOrbit
#check @CharTwo.PhaseTwo.AC.ColumnOrbit.visible
#print axioms CharTwo.PhaseTwo.AC.ColumnOrbit.visible
#check @CharTwo.PhaseTwo.AC.visible_central
#print axioms CharTwo.PhaseTwo.AC.visible_central
#check @CharTwo.PhaseTwo.AC.Realization
#print axioms CharTwo.PhaseTwo.AC.Realization
#check @CharTwo.PhaseTwo.AC.from_columns
#print axioms CharTwo.PhaseTwo.AC.from_columns
#check @CharTwo.PhaseTwo.AC.spinWeights
#print axioms CharTwo.PhaseTwo.AC.spinWeights
#check @CharTwo.PhaseTwo.AC.coincide
#print axioms CharTwo.PhaseTwo.AC.coincide
#check @CharTwo.PhaseTwo.AC.Marks
#print axioms CharTwo.PhaseTwo.AC.Marks
#check @CharTwo.PhaseTwo.AC.Profiles
#print axioms CharTwo.PhaseTwo.AC.Profiles
#check @CharTwo.PhaseTwo.AC.entry_pair
#print axioms CharTwo.PhaseTwo.AC.entry_pair
#check @CharTwo.PhaseTwo.AC.edge_ne
#print axioms CharTwo.PhaseTwo.AC.edge_ne
#check @CharTwo.PhaseTwo.AC.SpinFrame.profiles
#print axioms CharTwo.PhaseTwo.AC.SpinFrame.profiles
#check @CharTwo.PhaseTwo.AC.Fundamental.dominant
#print axioms CharTwo.PhaseTwo.AC.Fundamental.dominant
#check @CharTwo.PhaseTwo.AC.spin_square
#print axioms CharTwo.PhaseTwo.AC.spin_square
#check @CharTwo.PhaseTwo.AC.SpinTable
#print axioms CharTwo.PhaseTwo.AC.SpinTable
#check @CharTwo.PhaseTwo.AC.SpinFamily
#print axioms CharTwo.PhaseTwo.AC.SpinFamily
#check @CharTwo.PhaseTwo.AC.SpinFrame.table
#print axioms CharTwo.PhaseTwo.AC.SpinFrame.table
#check @CharTwo.PhaseTwo.AC.SpinFrame.family
#print axioms CharTwo.PhaseTwo.AC.SpinFrame.family
#check @CharTwo.PhaseTwo.AC.Piece
#print axioms CharTwo.PhaseTwo.AC.Piece
#check @CharTwo.PhaseTwo.AC.Piece.act
#print axioms CharTwo.PhaseTwo.AC.Piece.act
#check @CharTwo.PhaseTwo.AC.Piece.zero
#print axioms CharTwo.PhaseTwo.AC.Piece.zero
#check @CharTwo.PhaseTwo.AC.Piece.form
#print axioms CharTwo.PhaseTwo.AC.Piece.form
#check @CharTwo.PhaseTwo.AC.sample
#print axioms CharTwo.PhaseTwo.AC.sample
#check @CharTwo.PhaseTwo.AC.Rule
#print axioms CharTwo.PhaseTwo.AC.Rule
#check @CharTwo.PhaseTwo.AC.Rule.plus
#print axioms CharTwo.PhaseTwo.AC.Rule.plus
#check @CharTwo.PhaseTwo.AC.Rule.minus
#print axioms CharTwo.PhaseTwo.AC.Rule.minus
#check @CharTwo.PhaseTwo.AC.SpinTable.first
#print axioms CharTwo.PhaseTwo.AC.SpinTable.first
#check @CharTwo.PhaseTwo.AC.SpinTable.middle
#print axioms CharTwo.PhaseTwo.AC.SpinTable.middle
#check @CharTwo.PhaseTwo.AC.SpinTable.third
#print axioms CharTwo.PhaseTwo.AC.SpinTable.third
#check @CharTwo.PhaseTwo.AC.SpinTable.fourth
#print axioms CharTwo.PhaseTwo.AC.SpinTable.fourth
#check @CharTwo.PhaseTwo.AC.SpinTable.merged
#print axioms CharTwo.PhaseTwo.AC.SpinTable.merged
#check @CharTwo.PhaseTwo.AC.SpinTable.rule
#print axioms CharTwo.PhaseTwo.AC.SpinTable.rule
#check @CharTwo.PhaseTwo.AC.fold_0
#print axioms CharTwo.PhaseTwo.AC.fold_0
#check @CharTwo.PhaseTwo.AC.fold_1
#print axioms CharTwo.PhaseTwo.AC.fold_1
#check @CharTwo.PhaseTwo.AC.fold_2
#print axioms CharTwo.PhaseTwo.AC.fold_2
#check @CharTwo.PhaseTwo.AC.fold_3
#print axioms CharTwo.PhaseTwo.AC.fold_3
#check @CharTwo.PhaseTwo.AC.SpinTable.column
#print axioms CharTwo.PhaseTwo.AC.SpinTable.column
#check @CharTwo.PhaseTwo.AC.sample_eq_zero
#print axioms CharTwo.PhaseTwo.AC.sample_eq_zero
#check @CharTwo.PhaseTwo.AC.SpinFamily.orbit
#print axioms CharTwo.PhaseTwo.AC.SpinFamily.orbit
#check @CharTwo.PhaseTwo.AC.spin_lesser
#print axioms CharTwo.PhaseTwo.AC.spin_lesser
#check @CharTwo.PhaseTwo.AC.SpinFamily.initial
#print axioms CharTwo.PhaseTwo.AC.SpinFamily.initial
#check @CharTwo.PhaseTwo.AC.SectionWeight.left_scale
#print axioms CharTwo.PhaseTwo.AC.SectionWeight.left_scale
#check @CharTwo.PhaseTwo.AC.SpinFamily.torus
#print axioms CharTwo.PhaseTwo.AC.SpinFamily.torus
#check @CharTwo.PhaseTwo.AC.SpinFamily.isotropic
#print axioms CharTwo.PhaseTwo.AC.SpinFamily.isotropic
#check @CharTwo.PhaseTwo.AC.spin_realization
#print axioms CharTwo.PhaseTwo.AC.spin_realization
#check @CharTwo.PhaseTwo.AC.SpinData.test
#print axioms CharTwo.PhaseTwo.AC.SpinData.test
#check @CharTwo.PhaseTwo.AC.shortTop
#print axioms CharTwo.PhaseTwo.AC.shortTop
#check @CharTwo.PhaseTwo.AC.hexWeight
#print axioms CharTwo.PhaseTwo.AC.hexWeight
#check @CharTwo.PhaseTwo.AC.Hexagon.ne
#print axioms CharTwo.PhaseTwo.AC.Hexagon.ne
#check @CharTwo.PhaseTwo.AC.Hexagon.sm
#print axioms CharTwo.PhaseTwo.AC.Hexagon.sm
#check @CharTwo.PhaseTwo.AC.Hexagon.ms
#print axioms CharTwo.PhaseTwo.AC.Hexagon.ms
#check @CharTwo.PhaseTwo.AC.diag_pair
#print axioms CharTwo.PhaseTwo.AC.diag_pair
#check @CharTwo.PhaseTwo.AC.Hexagon.top_s
#print axioms CharTwo.PhaseTwo.AC.Hexagon.top_s
#check @CharTwo.PhaseTwo.AC.Hexagon.top_m
#print axioms CharTwo.PhaseTwo.AC.Hexagon.top_m
#check @CharTwo.PhaseTwo.AC.Hexagon.top_nonzero
#print axioms CharTwo.PhaseTwo.AC.Hexagon.top_nonzero
#check @CharTwo.PhaseTwo.AC.Hexagon.fundamental
#print axioms CharTwo.PhaseTwo.AC.Hexagon.fundamental
#check @CharTwo.PhaseTwo.AC.Hexagon.separates
#print axioms CharTwo.PhaseTwo.AC.Hexagon.separates
#check @CharTwo.PhaseTwo.AC.Hexagon.root
#print axioms CharTwo.PhaseTwo.AC.Hexagon.root
#check @CharTwo.PhaseTwo.AC.Hexagon.longer
#print axioms CharTwo.PhaseTwo.AC.Hexagon.longer
#check @CharTwo.PhaseTwo.AC.quadratic_fixed
#print axioms CharTwo.PhaseTwo.AC.quadratic_fixed
#check @CharTwo.PhaseTwo.AC.quadratic_reverse
#print axioms CharTwo.PhaseTwo.AC.quadratic_reverse
#check @CharTwo.PhaseTwo.AC.SectionWeight.large
#print axioms CharTwo.PhaseTwo.AC.SectionWeight.large
#check @CharTwo.PhaseTwo.AC.Hexagon.quadratic
#print axioms CharTwo.PhaseTwo.AC.Hexagon.quadratic
#check @CharTwo.PhaseTwo.AC.HexTable
#print axioms CharTwo.PhaseTwo.AC.HexTable
#check @CharTwo.PhaseTwo.AC.HexFamily
#print axioms CharTwo.PhaseTwo.AC.HexFamily
#check @CharTwo.PhaseTwo.AC.Hexagon.family
#print axioms CharTwo.PhaseTwo.AC.Hexagon.family
#check @CharTwo.PhaseTwo.AC.hex_lesser
#print axioms CharTwo.PhaseTwo.AC.hex_lesser
#check @CharTwo.PhaseTwo.AC.HexFamily.initial
#print axioms CharTwo.PhaseTwo.AC.HexFamily.initial
#check @CharTwo.PhaseTwo.AC.SectionWeight.ad
#print axioms CharTwo.PhaseTwo.AC.SectionWeight.ad
#check @CharTwo.PhaseTwo.AC.SectionWeight.tangent
#print axioms CharTwo.PhaseTwo.AC.SectionWeight.tangent
#check @CharTwo.PhaseTwo.AC.SectionWeight.no_jet
#print axioms CharTwo.PhaseTwo.AC.SectionWeight.no_jet
#check @CharTwo.PhaseTwo.AC.square_velocity
#print axioms CharTwo.PhaseTwo.AC.square_velocity
#check @CharTwo.PhaseTwo.AC.translated_square
#print axioms CharTwo.PhaseTwo.AC.translated_square
#check @CharTwo.PhaseTwo.AC.six
#print axioms CharTwo.PhaseTwo.AC.six
#check @CharTwo.PhaseTwo.AC.left_mul
#print axioms CharTwo.PhaseTwo.AC.left_mul
#check @CharTwo.PhaseTwo.AC.left_sq
#print axioms CharTwo.PhaseTwo.AC.left_sq
#check @CharTwo.PhaseTwo.AC.HexFamily.torus
#print axioms CharTwo.PhaseTwo.AC.HexFamily.torus
#check @CharTwo.PhaseTwo.AC.HexTable.short
#print axioms CharTwo.PhaseTwo.AC.HexTable.short
#check @CharTwo.PhaseTwo.AC.HexTable.long
#print axioms CharTwo.PhaseTwo.AC.HexTable.long
#check @CharTwo.PhaseTwo.AC.square_step
#print axioms CharTwo.PhaseTwo.AC.square_step
#check @CharTwo.PhaseTwo.AC.HexFamily.square
#print axioms CharTwo.PhaseTwo.AC.HexFamily.square
#check @CharTwo.PhaseTwo.AC.fill
#print axioms CharTwo.PhaseTwo.AC.fill
#check @CharTwo.PhaseTwo.AC.equal_squares
#print axioms CharTwo.PhaseTwo.AC.equal_squares
#check @CharTwo.PhaseTwo.AC.HexTable.middle
#print axioms CharTwo.PhaseTwo.AC.HexTable.middle
#check @CharTwo.PhaseTwo.AC.HexTable.column
#print axioms CharTwo.PhaseTwo.AC.HexTable.column
#check @CharTwo.PhaseTwo.AC.HexFamily.fill_initial
#print axioms CharTwo.PhaseTwo.AC.HexFamily.fill_initial
#check @CharTwo.PhaseTwo.AC.fill_form
#print axioms CharTwo.PhaseTwo.AC.fill_form
#check @CharTwo.PhaseTwo.AC.HexFamily.orbit
#print axioms CharTwo.PhaseTwo.AC.HexFamily.orbit
#check @CharTwo.PhaseTwo.AC.Hexagon.realization
#print axioms CharTwo.PhaseTwo.AC.Hexagon.realization
#check @CharTwo.PhaseTwo.AC.Hexagon.test
#print axioms CharTwo.PhaseTwo.AC.Hexagon.test
#check @CharTwo.PhaseTwo.AC.small_test
#print axioms CharTwo.PhaseTwo.AC.small_test
