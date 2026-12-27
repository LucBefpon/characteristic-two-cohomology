import PhaseTwo.HeightSplitting
import PhaseTwo.HeightGraded

/-! # Scalar compatibility of height symbols of the splitting and the bar comparison -/
namespace PhaseTwo.CohomologyHeight
noncomputable section
open CharTwo CharTwo.AffineGroup HeightField HeightGraded FrobeniusAction
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 850000

variable {K A : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
  [Algebra.FiniteType K A] {G : AffineGroup K A}

variable (red : G.Reductive) (L : Type) [Field L] [Algebra K L] [CharP L 2]

theorem H_base : Base (H red) (H (red.extendField L)) (G.scalarExt L) :=
  half_height_base red (G.scalarExt_extends L) (G.scalarExt_coaction L)

theorem BarH_base : Base (BarH red) (BarH (red.extendField L)) (G.scalarBarH L) :=
  half_height_base red (G.scalarBarH_extends L) (G.scalarBarH_coaction L)

theorem T_base : Base (T red) (T (red.extendField L)) (G.scalarT L) :=
  half_height_base red (G.scalarT_extends L) (G.scalarT_coaction L)

theorem splitGr_scalar (z : (H red).Gr) :
    splitGr (red.extendField L) ((H_base red L).theta z) =
      (T_base red L).theta (splitGr red z) :=
  (H_base red L).theta_equiv (T_base red L) (forward red) (backward red)
    (forward (red.extendField L)) (backward (red.extendField L)) (splitting_scalar red L) z

theorem splitRees_scalar (z : (H red).rees) :
    splitRees (red.extendField L) ((H_base red L).reesMap z) =
      (T_base red L).reesMap (splitRees red z) :=
  (H_base red L).rees_natural (T_base red L) (splitting_scalar red L) (forward red)
    (forward (red.extendField L)) z

theorem barGr_scalar (z : (BarH red).Gr) :
    barGr (red.extendField L) ((BarH_base red L).theta z) =
      (H_base red L).theta (barGr red z) :=
  (BarH_base red L).theta_equiv (H_base red L) (bar_forward red) (bar_backward red)
    (bar_forward (red.extendField L)) (bar_backward (red.extendField L)) (fun x => (G.scalarExt_bar L x).symm) z

theorem barRees_scalar (z : (BarH red).rees) :
    barRees (red.extendField L) ((BarH_base red L).reesMap z) =
      (H_base red L).reesMap (barRees red z) :=
  (BarH_base red L).rees_natural (H_base red L) (fun x => (G.scalarExt_bar L x).symm) (bar_forward red)
    (bar_forward (red.extendField L)) z

end
end PhaseTwo.CohomologyHeight
