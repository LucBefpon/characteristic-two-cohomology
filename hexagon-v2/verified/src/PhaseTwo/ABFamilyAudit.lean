import PhaseTwo.ABFamilyRigidity
import PhaseTwo.ABFamilySystem
import PhaseTwo.ABFamilyTensor
import PhaseTwo.ABFamilyAction
import PhaseTwo.ABFamilyDef
import PhaseTwo.ABFamilyError
import PhaseTwo.ABFamilyPieces
import PhaseTwo.ABFamilyPoints
import PhaseTwo.ABFamilyOrder
import PhaseTwo.ABFamilySymbols
import PhaseTwo.ABFamilyUnique
import PhaseTwo.ABFamilyUniversal
import PhaseTwo.ABFamilyCompatible

open PhaseTwo.ABFamily

#check @PhaseTwo.ABFamily.extend_leibniz
#print axioms PhaseTwo.ABFamily.extend_leibniz
#check @PhaseTwo.ABFamily.no_raising
#print axioms PhaseTwo.ABFamily.no_raising
#check @PhaseTwo.ABFamily.raise_step
#print axioms PhaseTwo.ABFamily.raise_step
#check @PhaseTwo.ABFamily.simultaneous
#print axioms PhaseTwo.ABFamily.simultaneous
#check @PhaseTwo.ABFamily.expansion
#print axioms PhaseTwo.ABFamily.expansion
#check @PhaseTwo.ABFamily.slice_mul
#print axioms PhaseTwo.ABFamily.slice_mul
#check @PhaseTwo.ABFamily.mem_iff
#print axioms PhaseTwo.ABFamily.mem_iff
#check @PhaseTwo.ABFamily.coaction
#print axioms PhaseTwo.ABFamily.coaction
#check @PhaseTwo.ABFamily.operator_tmul
#print axioms PhaseTwo.ABFamily.operator_tmul
#check @PhaseTwo.ABFamily.action
#print axioms PhaseTwo.ABFamily.action
#check @PhaseTwo.ABFamily.action_tmul
#print axioms PhaseTwo.ABFamily.action_tmul
#check @PhaseTwo.ABFamily.action_slice
#print axioms PhaseTwo.ABFamily.action_slice
#check @PhaseTwo.ABFamily.equivariant
#print axioms PhaseTwo.ABFamily.equivariant
#check @PhaseTwo.ABFamily.order
#print axioms PhaseTwo.ABFamily.order
#check @PhaseTwo.ABFamily.Lifts
#print axioms PhaseTwo.ABFamily.Lifts
#check @PhaseTwo.ABFamily.IsFamily
#print axioms PhaseTwo.ABFamily.IsFamily
#check @PhaseTwo.ABFamily.constant
#print axioms PhaseTwo.ABFamily.constant
#check @PhaseTwo.ABFamily.constant_tmul
#print axioms PhaseTwo.ABFamily.constant_tmul
#check @PhaseTwo.ABFamily.constant_family
#print axioms PhaseTwo.ABFamily.constant_family
#check @PhaseTwo.ABFamily.delta
#print axioms PhaseTwo.ABFamily.delta
#check @PhaseTwo.ABFamily.delta_apply
#print axioms PhaseTwo.ABFamily.delta_apply
#check @PhaseTwo.ABFamily.coeff
#print axioms PhaseTwo.ABFamily.coeff
#check @PhaseTwo.ABFamily.coeff_apply
#print axioms PhaseTwo.ABFamily.coeff_apply
#check @PhaseTwo.ABFamily.delta_mul
#print axioms PhaseTwo.ABFamily.delta_mul
#check @PhaseTwo.ABFamily.error_formula
#print axioms PhaseTwo.ABFamily.error_formula
#check @PhaseTwo.ABFamily.delta_action
#print axioms PhaseTwo.ABFamily.delta_action
#check @PhaseTwo.ABFamily.coeff_action
#print axioms PhaseTwo.ABFamily.coeff_action
#check @PhaseTwo.ABFamily.piece_iff
#print axioms PhaseTwo.ABFamily.piece_iff
#check @PhaseTwo.ABFamily.ideal_extension
#print axioms PhaseTwo.ABFamily.ideal_extension
#check @PhaseTwo.ABFamily.congr_slice
#print axioms PhaseTwo.ABFamily.congr_slice
#check @PhaseTwo.ABFamily.action_point
#print axioms PhaseTwo.ABFamily.action_point
#check @PhaseTwo.ABFamily.value
#print axioms PhaseTwo.ABFamily.value
#check @PhaseTwo.ABFamily.along_value
#print axioms PhaseTwo.ABFamily.along_value
#check @PhaseTwo.ABFamily.product_decompose
#print axioms PhaseTwo.ABFamily.product_decompose
#check @PhaseTwo.ABFamily.test_iff
#print axioms PhaseTwo.ABFamily.test_iff
#check @PhaseTwo.ABFamily.mul_mapped
#print axioms PhaseTwo.ABFamily.mul_mapped
#check @PhaseTwo.ABFamily.mul_extended
#print axioms PhaseTwo.ABFamily.mul_extended
#check @PhaseTwo.ABFamily.order_mul
#print axioms PhaseTwo.ABFamily.order_mul
#check @PhaseTwo.ABFamily.Lifts.any
#print axioms PhaseTwo.ABFamily.Lifts.any
#check @PhaseTwo.ABFamily.lifts_iff
#print axioms PhaseTwo.ABFamily.lifts_iff
#check @PhaseTwo.ABFamily.raises_iff
#print axioms PhaseTwo.ABFamily.raises_iff
#check @PhaseTwo.ABFamily.ExactSymbols
#print axioms PhaseTwo.ABFamily.ExactSymbols
#check @PhaseTwo.ABFamily.constant_slice
#print axioms PhaseTwo.ABFamily.constant_slice
#check @PhaseTwo.ABFamily.symbol_of_difference
#print axioms PhaseTwo.ABFamily.symbol_of_difference
#check @PhaseTwo.ABFamily.Lifts.congruent
#print axioms PhaseTwo.ABFamily.Lifts.congruent
#check @PhaseTwo.ABFamily.exact_iff
#print axioms PhaseTwo.ABFamily.exact_iff
#check @PhaseTwo.ABFamily.quadratic
#print axioms PhaseTwo.ABFamily.quadratic
#check @PhaseTwo.ABFamily.IsFamily.delta_zero
#print axioms PhaseTwo.ABFamily.IsFamily.delta_zero
#check @PhaseTwo.ABFamily.IsFamily.tmul
#print axioms PhaseTwo.ABFamily.IsFamily.tmul
#check @PhaseTwo.ABFamily.family_iff
#print axioms PhaseTwo.ABFamily.family_iff
#check @PhaseTwo.ABFamily.unique_family
#print axioms PhaseTwo.ABFamily.unique_family
#check @PhaseTwo.ABFamily.unique_iso
#print axioms PhaseTwo.ABFamily.unique_iso
#check @PhaseTwo.ABFamily.characterize
#print axioms PhaseTwo.ABFamily.characterize
#check @PhaseTwo.ABFamily.IsFamily.strict
#print axioms PhaseTwo.ABFamily.IsFamily.strict
#check @PhaseTwo.ABFamily.natural
#print axioms PhaseTwo.ABFamily.natural
#check @PhaseTwo.ABFamily.compatible
#print axioms PhaseTwo.ABFamily.compatible
#check @PhaseTwo.ABFamily.central
#print axioms PhaseTwo.ABFamily.central
#check @PhaseTwo.ABFamily.levi
#print axioms PhaseTwo.ABFamily.levi
