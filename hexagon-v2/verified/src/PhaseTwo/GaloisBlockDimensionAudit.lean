import PhaseTwo.GaloisBlockInternal
import PhaseTwo.GaloisBlockFiniteSum
import PhaseTwo.GaloisBlockFiniteEquiv
import PhaseTwo.GaloisBlockFiniteRank
import PhaseTwo.GaloisBlockRanks
import PhaseTwo.GaloisBlockPiece
import PhaseTwo.GaloisBlockConstant
import PhaseTwo.GaloisBlockCardinality

open PhaseTwo.GaloisBlock

#check @PhaseTwo.GaloisBlock.independent
#print axioms PhaseTwo.GaloisBlock.independent
#check @PhaseTwo.GaloisBlock.reconstruct
#print axioms PhaseTwo.GaloisBlock.reconstruct
#check @PhaseTwo.GaloisBlock.internal
#print axioms PhaseTwo.GaloisBlock.internal
#check @PhaseTwo.GaloisBlock.directSum_internal
#print axioms PhaseTwo.GaloisBlock.directSum_internal
#check @PhaseTwo.GaloisBlock.component_sum
#print axioms PhaseTwo.GaloisBlock.component_sum
#check @PhaseTwo.GaloisBlock.sum_component
#print axioms PhaseTwo.GaloisBlock.sum_component
#check @PhaseTwo.GaloisBlock.finite_range
#print axioms PhaseTwo.GaloisBlock.finite_range
#check @PhaseTwo.GaloisBlock.finite_sum_idem
#print axioms PhaseTwo.GaloisBlock.finite_sum_idem
#check @PhaseTwo.GaloisBlock.finite_split
#print axioms PhaseTwo.GaloisBlock.finite_split
#check @PhaseTwo.GaloisBlock.parts
#print axioms PhaseTwo.GaloisBlock.parts
#check @PhaseTwo.GaloisBlock.parts_bijective
#print axioms PhaseTwo.GaloisBlock.parts_bijective
#check @PhaseTwo.GaloisBlock.finiteEquiv
#print axioms PhaseTwo.GaloisBlock.finiteEquiv
#check @PhaseTwo.GaloisBlock.finiteEquiv_apply
#print axioms PhaseTwo.GaloisBlock.finiteEquiv_apply
#check @PhaseTwo.GaloisBlock.finiteEquiv_symm
#print axioms PhaseTwo.GaloisBlock.finiteEquiv_symm
#check @PhaseTwo.GaloisBlock.finite_rank
#print axioms PhaseTwo.GaloisBlock.finite_rank
#check @PhaseTwo.GaloisBlock.finite_finite
#print axioms PhaseTwo.GaloisBlock.finite_finite
#check @PhaseTwo.GaloisBlock.finite_finrank
#print axioms PhaseTwo.GaloisBlock.finite_finrank
#check @PhaseTwo.GaloisBlock.total_rank
#print axioms PhaseTwo.GaloisBlock.total_rank
#check @PhaseTwo.GaloisBlock.System.pr_internal
#print axioms PhaseTwo.GaloisBlock.System.pr_internal
#check @PhaseTwo.GaloisBlock.System.pr_direct
#print axioms PhaseTwo.GaloisBlock.System.pr_direct
#check @PhaseTwo.GaloisBlock.System.pr_total_rank
#print axioms PhaseTwo.GaloisBlock.System.pr_total_rank
#check @PhaseTwo.GaloisBlock.System.block_range
#print axioms PhaseTwo.GaloisBlock.System.block_range
#check @PhaseTwo.GaloisBlock.System.blockEquiv
#print axioms PhaseTwo.GaloisBlock.System.blockEquiv
#check @PhaseTwo.GaloisBlock.System.block_rank
#print axioms PhaseTwo.GaloisBlock.System.block_rank
#check @PhaseTwo.GaloisBlock.System.block_finite
#print axioms PhaseTwo.GaloisBlock.System.block_finite
#check @PhaseTwo.GaloisBlock.System.block_finrank
#print axioms PhaseTwo.GaloisBlock.System.block_finrank
#check @PhaseTwo.GaloisBlock.System.ground_range
#print axioms PhaseTwo.GaloisBlock.System.ground_range
#check @PhaseTwo.GaloisBlock.System.groundEquiv
#print axioms PhaseTwo.GaloisBlock.System.groundEquiv
#check @PhaseTwo.GaloisBlock.System.ground_rank
#print axioms PhaseTwo.GaloisBlock.System.ground_rank
#check @PhaseTwo.GaloisBlock.System.ground_finite
#print axioms PhaseTwo.GaloisBlock.System.ground_finite
#check @PhaseTwo.GaloisBlock.System.ground_finrank
#print axioms PhaseTwo.GaloisBlock.System.ground_finrank
#check @PhaseTwo.GaloisBlock.System.piece_base
#print axioms PhaseTwo.GaloisBlock.System.piece_base
#check @PhaseTwo.GaloisBlock.System.pieceEquiv
#print axioms PhaseTwo.GaloisBlock.System.pieceEquiv
#check @PhaseTwo.GaloisBlock.System.pieceEquiv_tmul
#print axioms PhaseTwo.GaloisBlock.System.pieceEquiv_tmul
#check @PhaseTwo.GaloisBlock.System.piece_rank
#print axioms PhaseTwo.GaloisBlock.System.piece_rank
#check @PhaseTwo.GaloisBlock.System.piece_finite
#print axioms PhaseTwo.GaloisBlock.System.piece_finite
#check @PhaseTwo.GaloisBlock.System.piece_finrank
#print axioms PhaseTwo.GaloisBlock.System.piece_finrank
#check @PhaseTwo.GaloisBlock.System.piece_total_rank
#print axioms PhaseTwo.GaloisBlock.System.piece_total_rank
#check @PhaseTwo.GaloisBlock.System.moveEquiv
#print axioms PhaseTwo.GaloisBlock.System.moveEquiv
#check @PhaseTwo.GaloisBlock.System.moveEquiv_smul
#print axioms PhaseTwo.GaloisBlock.System.moveEquiv_smul
#check @PhaseTwo.GaloisBlock.System.move_rank
#print axioms PhaseTwo.GaloisBlock.System.move_rank
#check @PhaseTwo.GaloisBlock.System.move_finrank
#print axioms PhaseTwo.GaloisBlock.System.move_finrank
#check @PhaseTwo.GaloisBlock.System.orbit_finite
#print axioms PhaseTwo.GaloisBlock.System.orbit_finite
#check @PhaseTwo.GaloisBlock.System.block_rank_eq
#print axioms PhaseTwo.GaloisBlock.System.block_rank_eq
#check @PhaseTwo.GaloisBlock.System.block_finrank_eq
#print axioms PhaseTwo.GaloisBlock.System.block_finrank_eq
#check @PhaseTwo.GaloisBlock.System.ground_rank_eq
#print axioms PhaseTwo.GaloisBlock.System.ground_rank_eq
#check @PhaseTwo.GaloisBlock.System.ground_finrank_eq
#print axioms PhaseTwo.GaloisBlock.System.ground_finrank_eq
#check @PhaseTwo.GaloisBlock.System.piece_rank_eq
#print axioms PhaseTwo.GaloisBlock.System.piece_rank_eq
#check @PhaseTwo.GaloisBlock.System.piece_finite_of_mem
#print axioms PhaseTwo.GaloisBlock.System.piece_finite_of_mem
#check @PhaseTwo.GaloisBlock.System.piece_finrank_eq
#print axioms PhaseTwo.GaloisBlock.System.piece_finrank_eq
