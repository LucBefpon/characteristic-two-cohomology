import PhaseTwo.GaloisVectorSpace
import PhaseTwo.GaloisVectorTransport
import PhaseTwo.GaloisVectorEquiv
import PhaseTwo.GaloisVectorExtend
import PhaseTwo.GaloisVectorRecovery
import PhaseTwo.GaloisVectorScalar
import PhaseTwo.GaloisVectorRise
import PhaseTwo.GaloisVectorEmbed
import PhaseTwo.GaloisVectorTensor
import PhaseTwo.GaloisVectorAction
import PhaseTwo.GaloisVectorRational
import PhaseTwo.GaloisVectorCoaction
import PhaseTwo.GaloisVectorPiece
import PhaseTwo.GaloisVectorDown
import PhaseTwo.GaloisVectorGround
import PhaseTwo.GaloisVectorField

open PhaseTwo.GaloisBlock

#check @PhaseTwo.GaloisBlock.System.fixedSpace
#print axioms PhaseTwo.GaloisBlock.System.fixedSpace
#check @PhaseTwo.GaloisBlock.System.mem_fixedSpace
#print axioms PhaseTwo.GaloisBlock.System.mem_fixedSpace
#check @PhaseTwo.GaloisBlock.System.fixedSpace_range
#print axioms PhaseTwo.GaloisBlock.System.fixedSpace_range
#check @PhaseTwo.GaloisBlock.System.move_ground
#print axioms PhaseTwo.GaloisBlock.System.move_ground
#check @PhaseTwo.GaloisBlock.System.read_mem
#print axioms PhaseTwo.GaloisBlock.System.read_mem
#check @PhaseTwo.GaloisBlock.System.readFixed
#print axioms PhaseTwo.GaloisBlock.System.readFixed
#check @PhaseTwo.GaloisBlock.System.readFixed_apply
#print axioms PhaseTwo.GaloisBlock.System.readFixed_apply
#check @PhaseTwo.GaloisBlock.System.permute_unique
#print axioms PhaseTwo.GaloisBlock.System.permute_unique
#check @PhaseTwo.GaloisBlock.System.translate
#print axioms PhaseTwo.GaloisBlock.System.translate
#check @PhaseTwo.GaloisBlock.System.translate_move
#print axioms PhaseTwo.GaloisBlock.System.translate_move
#check @PhaseTwo.GaloisBlock.System.translate_self
#print axioms PhaseTwo.GaloisBlock.System.translate_self
#check @PhaseTwo.GaloisBlock.System.translate_pr
#print axioms PhaseTwo.GaloisBlock.System.translate_pr
#check @PhaseTwo.GaloisBlock.System.translate_action
#print axioms PhaseTwo.GaloisBlock.System.translate_action
#check @PhaseTwo.GaloisBlock.System.orbitTrace
#print axioms PhaseTwo.GaloisBlock.System.orbitTrace
#check @PhaseTwo.GaloisBlock.System.orbitTrace_fixed
#print axioms PhaseTwo.GaloisBlock.System.orbitTrace_fixed
#check @PhaseTwo.GaloisBlock.System.orbitTrace_pr
#print axioms PhaseTwo.GaloisBlock.System.orbitTrace_pr
#check @PhaseTwo.GaloisBlock.System.orbitTrace_block
#print axioms PhaseTwo.GaloisBlock.System.orbitTrace_block
#check @PhaseTwo.GaloisBlock.System.orbitTrace_read
#print axioms PhaseTwo.GaloisBlock.System.orbitTrace_read
#check @PhaseTwo.GaloisBlock.System.fromTrace
#print axioms PhaseTwo.GaloisBlock.System.fromTrace
#check @PhaseTwo.GaloisBlock.System.fromTrace_one
#print axioms PhaseTwo.GaloisBlock.System.fromTrace_one
#check @PhaseTwo.GaloisBlock.System.fromTrace_mem
#print axioms PhaseTwo.GaloisBlock.System.fromTrace_mem
#check @PhaseTwo.GaloisBlock.System.fixedEquiv
#print axioms PhaseTwo.GaloisBlock.System.fixedEquiv
#check @PhaseTwo.GaloisBlock.System.fixedEquiv_apply
#print axioms PhaseTwo.GaloisBlock.System.fixedEquiv_apply
#check @PhaseTwo.GaloisBlock.System.fixedEquiv_symm_apply
#print axioms PhaseTwo.GaloisBlock.System.fixedEquiv_symm_apply
#check @PhaseTwo.GaloisBlock.System.fixedEquiv_projection
#print axioms PhaseTwo.GaloisBlock.System.fixedEquiv_projection
#check @PhaseTwo.GaloisBlock.System.extendFixed
#print axioms PhaseTwo.GaloisBlock.System.extendFixed
#check @PhaseTwo.GaloisBlock.System.extendFixed_tmul
#print axioms PhaseTwo.GaloisBlock.System.extendFixed_tmul
#check @PhaseTwo.GaloisBlock.System.extendFixed_read
#print axioms PhaseTwo.GaloisBlock.System.extendFixed_read
#check @PhaseTwo.GaloisBlock.System.extendFixed_range
#print axioms PhaseTwo.GaloisBlock.System.extendFixed_range
#check @PhaseTwo.GaloisBlock.System.restrict_stabilizes
#print axioms PhaseTwo.GaloisBlock.System.restrict_stabilizes
#check @PhaseTwo.GaloisBlock.System.extendFixed_permute
#print axioms PhaseTwo.GaloisBlock.System.extendFixed_permute
#check @PhaseTwo.GaloisBlock.System.trace_coordinate
#print axioms PhaseTwo.GaloisBlock.System.trace_coordinate
#check @PhaseTwo.GaloisBlock.System.extendFixed_injective
#print axioms PhaseTwo.GaloisBlock.System.extendFixed_injective
#check @PhaseTwo.GaloisBlock.System.extendEquiv
#print axioms PhaseTwo.GaloisBlock.System.extendEquiv
#check @PhaseTwo.GaloisBlock.System.extendEquiv_tmul
#print axioms PhaseTwo.GaloisBlock.System.extendEquiv_tmul
#check @PhaseTwo.GaloisBlock.System.fixedSpace_rank
#print axioms PhaseTwo.GaloisBlock.System.fixedSpace_rank
#check @PhaseTwo.GaloisBlock.System.fixedSpace_finrank
#print axioms PhaseTwo.GaloisBlock.System.fixedSpace_finrank
#check @PhaseTwo.GaloisBlock.System.fixedSpace_finite
#print axioms PhaseTwo.GaloisBlock.System.fixedSpace_finite
#check @PhaseTwo.GaloisBlock.System.fieldAction
#print axioms PhaseTwo.GaloisBlock.System.fieldAction
#check @PhaseTwo.GaloisBlock.System.fieldAction_apply
#print axioms PhaseTwo.GaloisBlock.System.fieldAction_apply
#check @PhaseTwo.GaloisBlock.System.fixedEquiv_fieldAction
#print axioms PhaseTwo.GaloisBlock.System.fixedEquiv_fieldAction
#check @PhaseTwo.GaloisBlock.System.fieldAction_injective
#print axioms PhaseTwo.GaloisBlock.System.fieldAction_injective
#check @PhaseTwo.GaloisBlock.System.readFixed_evaluation
#print axioms PhaseTwo.GaloisBlock.System.readFixed_evaluation
#check @PhaseTwo.GaloisBlock.System.commutant_preserves_piece
#print axioms PhaseTwo.GaloisBlock.System.commutant_preserves_piece
#check @PhaseTwo.GaloisBlock.System.fixedEquiv_evaluation
#print axioms PhaseTwo.GaloisBlock.System.fixedEquiv_evaluation
#check @PhaseTwo.GaloisBlock.System.fieldAction_evaluation
#print axioms PhaseTwo.GaloisBlock.System.fieldAction_evaluation
#check @PhaseTwo.GaloisBlock.System.fieldAction_range
#print axioms PhaseTwo.GaloisBlock.System.fieldAction_range
#check @PhaseTwo.GaloisBlock.Label.rise
#print axioms PhaseTwo.GaloisBlock.Label.rise
#check @PhaseTwo.GaloisBlock.Label.rise_apply
#print axioms PhaseTwo.GaloisBlock.Label.rise_apply
#check @PhaseTwo.GaloisBlock.Label.rise_tmul
#print axioms PhaseTwo.GaloisBlock.Label.rise_tmul
#check @PhaseTwo.GaloisBlock.Label.rise_injective
#print axioms PhaseTwo.GaloisBlock.Label.rise_injective
#check @PhaseTwo.GaloisBlock.Label.rise_fixed
#print axioms PhaseTwo.GaloisBlock.Label.rise_fixed
#check @PhaseTwo.GaloisBlock.Label.cancel_permute
#print axioms PhaseTwo.GaloisBlock.Label.cancel_permute
#check @PhaseTwo.GaloisBlock.Label.mem_rise
#print axioms PhaseTwo.GaloisBlock.Label.mem_rise
#check @PhaseTwo.GaloisBlock.System.rise_stabilizer
#print axioms PhaseTwo.GaloisBlock.System.rise_stabilizer
#check @PhaseTwo.GaloisBlock.System.rise_project
#print axioms PhaseTwo.GaloisBlock.System.rise_project
#check @PhaseTwo.GaloisBlock.System.fixedProject
#print axioms PhaseTwo.GaloisBlock.System.fixedProject
#check @PhaseTwo.GaloisBlock.System.fixedProject_apply
#print axioms PhaseTwo.GaloisBlock.System.fixedProject_apply
#check @PhaseTwo.GaloisBlock.System.fixedProject_ground
#print axioms PhaseTwo.GaloisBlock.System.fixedProject_ground
#check @PhaseTwo.GaloisBlock.System.fixedSpace_rise
#print axioms PhaseTwo.GaloisBlock.System.fixedSpace_rise
#check @PhaseTwo.GaloisBlock.System.fixedEmbed
#print axioms PhaseTwo.GaloisBlock.System.fixedEmbed
#check @PhaseTwo.GaloisBlock.System.rise_fixedEmbed
#print axioms PhaseTwo.GaloisBlock.System.rise_fixedEmbed
#check @PhaseTwo.GaloisBlock.System.fixedProject_fixedEmbed
#print axioms PhaseTwo.GaloisBlock.System.fixedProject_fixedEmbed
#check @PhaseTwo.GaloisBlock.System.fixedEmbed_injective
#print axioms PhaseTwo.GaloisBlock.System.fixedEmbed_injective
#check @PhaseTwo.GaloisBlock.System.fixedEmbed_range
#print axioms PhaseTwo.GaloisBlock.System.fixedEmbed_range
#check @PhaseTwo.GaloisBlock.Label.tensorEquiv
#print axioms PhaseTwo.GaloisBlock.Label.tensorEquiv
#check @PhaseTwo.GaloisBlock.Label.tensorEquiv_tmul
#print axioms PhaseTwo.GaloisBlock.Label.tensorEquiv_tmul
#check @PhaseTwo.GaloisBlock.Label.tensorEquiv_ambient
#print axioms PhaseTwo.GaloisBlock.Label.tensorEquiv_ambient
#check @PhaseTwo.GaloisBlock.Label.tensorEquiv_map
#print axioms PhaseTwo.GaloisBlock.Label.tensorEquiv_map
#check @PhaseTwo.GaloisBlock.Label.rise_coaction_one
#print axioms PhaseTwo.GaloisBlock.Label.rise_coaction_one
#check @PhaseTwo.GaloisBlock.Label.rise_coaction
#print axioms PhaseTwo.GaloisBlock.Label.rise_coaction
#check @PhaseTwo.GaloisBlock.Label.riseDual
#print axioms PhaseTwo.GaloisBlock.Label.riseDual
#check @PhaseTwo.GaloisBlock.Label.riseDual_apply
#print axioms PhaseTwo.GaloisBlock.Label.riseDual_apply
#check @PhaseTwo.GaloisBlock.Label.rise_slice
#print axioms PhaseTwo.GaloisBlock.Label.rise_slice
#check @PhaseTwo.GaloisBlock.Label.rise_action
#print axioms PhaseTwo.GaloisBlock.Label.rise_action
#check @PhaseTwo.GaloisBlock.System.geometric_stable
#print axioms PhaseTwo.GaloisBlock.System.geometric_stable
#check @PhaseTwo.GaloisBlock.System.geometric_induce
#print axioms PhaseTwo.GaloisBlock.System.geometric_induce
#check @PhaseTwo.GaloisBlock.System.geometricRep
#print axioms PhaseTwo.GaloisBlock.System.geometricRep
#check @PhaseTwo.GaloisBlock.System.geometricRep_intertwines
#print axioms PhaseTwo.GaloisBlock.System.geometricRep_intertwines
#check @PhaseTwo.GaloisBlock.System.fixedEmbed_stable
#print axioms PhaseTwo.GaloisBlock.System.fixedEmbed_stable
#check @PhaseTwo.GaloisBlock.System.fixed_induce
#print axioms PhaseTwo.GaloisBlock.System.fixed_induce
#check @PhaseTwo.GaloisBlock.System.fixedRep
#print axioms PhaseTwo.GaloisBlock.System.fixedRep
#check @PhaseTwo.GaloisBlock.System.fixedEmbed_intertwines
#print axioms PhaseTwo.GaloisBlock.System.fixedEmbed_intertwines
#check @PhaseTwo.GaloisBlock.System.fixedRep_action
#print axioms PhaseTwo.GaloisBlock.System.fixedRep_action
#check @PhaseTwo.GaloisBlock.System.fixedProject_intertwines
#print axioms PhaseTwo.GaloisBlock.System.fixedProject_intertwines
#check @PhaseTwo.GaloisBlock.System.tensor_subtype_injective
#print axioms PhaseTwo.GaloisBlock.System.tensor_subtype_injective
#check @PhaseTwo.GaloisBlock.System.extendEquiv_one
#print axioms PhaseTwo.GaloisBlock.System.extendEquiv_one
#check @PhaseTwo.GaloisBlock.System.extendEquiv_coaction
#print axioms PhaseTwo.GaloisBlock.System.extendEquiv_coaction
#check @PhaseTwo.GaloisBlock.System.fixedRep_split
#print axioms PhaseTwo.GaloisBlock.System.fixedRep_split
#check @PhaseTwo.GaloisBlock.System.projection_rational
#print axioms PhaseTwo.GaloisBlock.System.projection_rational
#check @PhaseTwo.GaloisBlock.System.piece_induce
#print axioms PhaseTwo.GaloisBlock.System.piece_induce
#check @PhaseTwo.GaloisBlock.System.pieceRep
#print axioms PhaseTwo.GaloisBlock.System.pieceRep
#check @PhaseTwo.GaloisBlock.System.pieceRep_intertwines
#print axioms PhaseTwo.GaloisBlock.System.pieceRep_intertwines
#check @PhaseTwo.GaloisBlock.System.pieceRep_action
#print axioms PhaseTwo.GaloisBlock.System.pieceRep_action
#check @PhaseTwo.GaloisBlock.System.readFixed_action
#print axioms PhaseTwo.GaloisBlock.System.readFixed_action
#check @PhaseTwo.GaloisBlock.System.fixedEquiv_action
#print axioms PhaseTwo.GaloisBlock.System.fixedEquiv_action
#check @PhaseTwo.GaloisBlock.Label.cancel_slice
#print axioms PhaseTwo.GaloisBlock.Label.cancel_slice
#check @PhaseTwo.GaloisBlock.Label.restrict_iff
#print axioms PhaseTwo.GaloisBlock.Label.restrict_iff
#check @PhaseTwo.GaloisBlock.System.ground_induce
#print axioms PhaseTwo.GaloisBlock.System.ground_induce
#check @PhaseTwo.GaloisBlock.System.groundRep
#print axioms PhaseTwo.GaloisBlock.System.groundRep
#check @PhaseTwo.GaloisBlock.System.fixedEquiv_symm_intertwines
#print axioms PhaseTwo.GaloisBlock.System.fixedEquiv_symm_intertwines
#check @PhaseTwo.GaloisBlock.System.fixedEquiv_intertwines
#print axioms PhaseTwo.GaloisBlock.System.fixedEquiv_intertwines
#check @PhaseTwo.GaloisBlock.System.groundRep_action
#print axioms PhaseTwo.GaloisBlock.System.groundRep_action
#check @PhaseTwo.GaloisBlock.System.groundRep_coaction
#print axioms PhaseTwo.GaloisBlock.System.groundRep_coaction
#check @PhaseTwo.GaloisBlock.System.fixedEquiv_test
#print axioms PhaseTwo.GaloisBlock.System.fixedEquiv_test
#check @PhaseTwo.GaloisBlock.System.fieldAction_intertwines
#print axioms PhaseTwo.GaloisBlock.System.fieldAction_intertwines
#check @PhaseTwo.GaloisBlock.System.fieldAction_test
#print axioms PhaseTwo.GaloisBlock.System.fieldAction_test
#check @PhaseTwo.GaloisBlock.System.readFixed_test
#print axioms PhaseTwo.GaloisBlock.System.readFixed_test
#check @PhaseTwo.GaloisBlock.System.piece_rank_field
#print axioms PhaseTwo.GaloisBlock.System.piece_rank_field
#check @PhaseTwo.GaloisBlock.System.piece_finrank_field
#print axioms PhaseTwo.GaloisBlock.System.piece_finrank_field
