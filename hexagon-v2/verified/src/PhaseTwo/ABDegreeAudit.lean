import PhaseTwo.ABDegreeSeries
import PhaseTwo.ABDegreeIntersect
import PhaseTwo.ABDegreeSection
import PhaseTwo.ABDegreeLine
import PhaseTwo.ABDegreeProject
import PhaseTwo.ABDegreeRetract
import PhaseTwo.ABDegreeFinite
import PhaseTwo.ABDegreeRational
import PhaseTwo.ABDegreeTransfer
import PhaseTwo.ABDegreeExact
import PhaseTwo.ABDegreeCompatible
import PhaseTwo.ABDegreeCohomology
import PhaseTwo.ABDegreeExt
import PhaseTwo.ABDegreeConjugate
import PhaseTwo.ABDegreeTate

open PhaseTwo.ABDegree

#check @PhaseTwo.ABDegree.Link
#print axioms PhaseTwo.ABDegree.Link
#check @PhaseTwo.ABDegree.Series
#print axioms PhaseTwo.ABDegree.Series
#check @PhaseTwo.ABDegree.series_induction
#print axioms PhaseTwo.ABDegree.series_induction
#check @PhaseTwo.ABDegree.Series.trans
#print axioms PhaseTwo.ABDegree.Series.trans
#check @PhaseTwo.ABDegree.Series.le
#print axioms PhaseTwo.ABDegree.Series.le
#check @PhaseTwo.ABDegree.Series.stable
#print axioms PhaseTwo.ABDegree.Series.stable
#check @PhaseTwo.ABDegree.Occurs
#print axioms PhaseTwo.ABDegree.Occurs
#check @PhaseTwo.ABDegree.first_step
#print axioms PhaseTwo.ABDegree.first_step
#check @PhaseTwo.ABDegree.Link.intersect
#print axioms PhaseTwo.ABDegree.Link.intersect
#check @PhaseTwo.ABDegree.Series.intersect
#print axioms PhaseTwo.ABDegree.Series.intersect
#check @PhaseTwo.ABDegree.Series.cut
#print axioms PhaseTwo.ABDegree.Series.cut
#check @PhaseTwo.ABDegree.Section
#print axioms PhaseTwo.ABDegree.Section
#check @PhaseTwo.ABDegree.Section.link
#print axioms PhaseTwo.ABDegree.Section.link
#check @PhaseTwo.ABDegree.Section.vanishes_off
#print axioms PhaseTwo.ABDegree.Section.vanishes_off
#check @PhaseTwo.ABDegree.Section.eval_proj
#print axioms PhaseTwo.ABDegree.Section.eval_proj
#check @PhaseTwo.ABDegree.Section.top_eval
#print axioms PhaseTwo.ABDegree.Section.top_eval
#check @PhaseTwo.ABDegree.section_exists
#print axioms PhaseTwo.ABDegree.section_exists
#check @PhaseTwo.ABDegree.Section.atOne
#print axioms PhaseTwo.ABDegree.Section.atOne
#check @PhaseTwo.ABDegree.Section.normalized
#print axioms PhaseTwo.ABDegree.Section.normalized
#check @PhaseTwo.ABDegree.Section.proj_line
#print axioms PhaseTwo.ABDegree.Section.proj_line
#check @PhaseTwo.ABDegree.Section.extend_matrix
#print axioms PhaseTwo.ABDegree.Section.extend_matrix
#check @PhaseTwo.ABDegree.Retracts
#print axioms PhaseTwo.ABDegree.Retracts
#check @PhaseTwo.ABDegree.Retracts.stable
#print axioms PhaseTwo.ABDegree.Retracts.stable
#check @PhaseTwo.ABDegree.Adapted
#print axioms PhaseTwo.ABDegree.Adapted
#check @PhaseTwo.ABDegree.Retracts.functional
#print axioms PhaseTwo.ABDegree.Retracts.functional
#check @PhaseTwo.ABDegree.Retracts.adapted
#print axioms PhaseTwo.ABDegree.Retracts.adapted
#check @PhaseTwo.ABDegree.stable_kernel
#print axioms PhaseTwo.ABDegree.stable_kernel
#check @PhaseTwo.ABDegree.Retracts.intersect
#print axioms PhaseTwo.ABDegree.Retracts.intersect
#check @PhaseTwo.ABDegree.Retracts.link
#print axioms PhaseTwo.ABDegree.Retracts.link
#check @PhaseTwo.ABDegree.Retracts.descend
#print axioms PhaseTwo.ABDegree.Retracts.descend
#check @PhaseTwo.ABDegree.Retracts.series
#print axioms PhaseTwo.ABDegree.Retracts.series
#check @PhaseTwo.ABDegree.common_stage
#print axioms PhaseTwo.ABDegree.common_stage
#check @PhaseTwo.ABDegree.stage_series
#print axioms PhaseTwo.ABDegree.stage_series
#check @PhaseTwo.ABDegree.Series.filtration
#print axioms PhaseTwo.ABDegree.Series.filtration
#check @PhaseTwo.ABDegree.algebra_sub
#print axioms PhaseTwo.ABDegree.algebra_sub
#check @PhaseTwo.ABDegree.FiniteGood
#print axioms PhaseTwo.ABDegree.FiniteGood
#check @PhaseTwo.ABDegree.Series.finiteGood
#print axioms PhaseTwo.ABDegree.Series.finiteGood
#check @PhaseTwo.ABDegree.Retracts.finite_series
#print axioms PhaseTwo.ABDegree.Retracts.finite_series
#check @PhaseTwo.ABDegree.Retracts.finiteGood
#print axioms PhaseTwo.ABDegree.Retracts.finiteGood
#check @PhaseTwo.ABDegree.Link.preimage
#print axioms PhaseTwo.ABDegree.Link.preimage
#check @PhaseTwo.ABDegree.Series.preimage
#print axioms PhaseTwo.ABDegree.Series.preimage
#check @PhaseTwo.ABDegree.induced
#print axioms PhaseTwo.ABDegree.induced
#check @PhaseTwo.ABDegree.induced_subtype
#print axioms PhaseTwo.ABDegree.induced_subtype
#check @PhaseTwo.ABDegree.induced_points
#print axioms PhaseTwo.ABDegree.induced_points
#check @PhaseTwo.ABDegree.Series.subtype
#print axioms PhaseTwo.ABDegree.Series.subtype
#check @PhaseTwo.ABDegree.FiniteRestriction
#print axioms PhaseTwo.ABDegree.FiniteRestriction
#check @PhaseTwo.ABDegree.onto_scalar
#print axioms PhaseTwo.ABDegree.onto_scalar
#check @PhaseTwo.ABDegree.induced_restriction
#print axioms PhaseTwo.ABDegree.induced_restriction
#check @PhaseTwo.ABDegree.series_kernel
#print axioms PhaseTwo.ABDegree.series_kernel
#check @PhaseTwo.ABDegree.exact_of_series
#print axioms PhaseTwo.ABDegree.exact_of_series
#check @PhaseTwo.ABDegree.retracts_kernel
#print axioms PhaseTwo.ABDegree.retracts_kernel
#check @PhaseTwo.ABDegree.onto_piece
#print axioms PhaseTwo.ABDegree.onto_piece
#check @PhaseTwo.ABDegree.compatible
#print axioms PhaseTwo.ABDegree.compatible
#check @PhaseTwo.ABDegree.piece
#print axioms PhaseTwo.ABDegree.piece
#check @PhaseTwo.ABDegree.projector
#print axioms PhaseTwo.ABDegree.projector
#check @PhaseTwo.ABDegree.projector_mem
#print axioms PhaseTwo.ABDegree.projector_mem
#check @PhaseTwo.ABDegree.projector_fixes
#print axioms PhaseTwo.ABDegree.projector_fixes
#check @PhaseTwo.ABDegree.restriction
#print axioms PhaseTwo.ABDegree.restriction
#check @PhaseTwo.ABDegree.restriction_apply
#print axioms PhaseTwo.ABDegree.restriction_apply
#check @PhaseTwo.ABDegree.pull_projector
#print axioms PhaseTwo.ABDegree.pull_projector
#check @PhaseTwo.ABDegree.projector_act
#print axioms PhaseTwo.ABDegree.projector_act
#check @PhaseTwo.ABDegree.retract_ext
#print axioms PhaseTwo.ABDegree.retract_ext
#check @PhaseTwo.ABDegree.retract_along
#print axioms PhaseTwo.ABDegree.retract_along
#check @PhaseTwo.ABDegree.finite_piece
#print axioms PhaseTwo.ABDegree.finite_piece
#check @PhaseTwo.ABDegree.theoremB_degree
#print axioms PhaseTwo.ABDegree.theoremB_degree
#check @PhaseTwo.ABDegree.conjugate
#print axioms PhaseTwo.ABDegree.conjugate
#check @PhaseTwo.ABDegree.conjugate_apply
#print axioms PhaseTwo.ABDegree.conjugate_apply
#check @PhaseTwo.ABDegree.Retracts.conjugate_top
#print axioms PhaseTwo.ABDegree.Retracts.conjugate_top
#check @PhaseTwo.ABDegree.finite_image
#print axioms PhaseTwo.ABDegree.finite_image
#check @PhaseTwo.ABDegree.move
#print axioms PhaseTwo.ABDegree.move
#check @PhaseTwo.ABDegree.tatePiece
#print axioms PhaseTwo.ABDegree.tatePiece
#check @PhaseTwo.ABDegree.tateProjector
#print axioms PhaseTwo.ABDegree.tateProjector
#check @PhaseTwo.ABDegree.retract_tate
#print axioms PhaseTwo.ABDegree.retract_tate
#check @PhaseTwo.ABDegree.finite_tatePiece
#print axioms PhaseTwo.ABDegree.finite_tatePiece
#check @PhaseTwo.ABDegree.pull_move
#print axioms PhaseTwo.ABDegree.pull_move
#check @PhaseTwo.ABDegree.pull_tateProjector
#print axioms PhaseTwo.ABDegree.pull_tateProjector
#check @PhaseTwo.ABDegree.pull_tatePiece
#print axioms PhaseTwo.ABDegree.pull_tatePiece
#check @PhaseTwo.ABDegree.tateRestriction
#print axioms PhaseTwo.ABDegree.tateRestriction
#check @PhaseTwo.ABDegree.theoremB_tateDegree
#print axioms PhaseTwo.ABDegree.theoremB_tateDegree
