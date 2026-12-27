import PhaseTwo.CartanChartLift
import PhaseTwo.GroundSections

/-! # The simultaneous section charts over a common splitting extension -/
namespace PhaseTwo.WeightBlock
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.Lattice GroundSection
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 700000
open CohomologyHeight HeightField HeightGraded FrobeniusAction
variable {K A : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] {G : AffineGroup K A} (red : G.Reductive)
variable {E L : Type} [Field E] [Algebra K E] [CharP E 2] [Field L] [Algebra E L]
    [CharP L 2] [IsAlgClosed L] {F : ((G.extendField E).extendField L).Flag} {d : F.Data}
    (p : GroundSection.Presentations (red.extendField E) d)

def extChart : Chart (extActions red).gr (H red).grade (Hdegree red) d :=
  Chart.lift (H_base red E).extends_theta
    ((H_base red E).theta_coaction (G.scalarExt_coaction E)
      (extActions red).onGr (extActions (red.extendField E)).onGr)
    (extActions (red.extendField E)).grFactor
    (H_base red E).grade (Hdegree_base red E) p.ext

def tateChart : Chart (tateActions red).gr (T red).grade (Tdegree red) d :=
  Chart.lift (T_base red E).extends_theta
    ((T_base red E).theta_coaction (G.scalarT_coaction E)
      (tateActions red).onGr (tateActions (red.extendField E)).onGr)
    (tateActions (red.extendField E)).grFactor
    (T_base red E).grade (Tdegree_base red E) p.tate

def barChart : Chart (barActions red).gr (BarH red).grade (Bdegree red) d :=
  Chart.lift (BarH_base red E).extends_theta
    ((BarH_base red E).theta_coaction (G.scalarBarH_coaction E)
      (barActions red).onGr (barActions (red.extendField E)).onGr)
    (barActions (red.extendField E)).grFactor
    (BarH_base red E).grade (Bdegree_base red E) p.bar

theorem split_chart (z : E ⊗[K] (H red).Gr) :
    (tateChart red p).iso.equiv
      (Algebra.TensorProduct.map (AlgHom.id E E) (splitGr red).toAlgHom z) =
      (extChart red p).iso.equiv z := by
  have he := tensor_square (H_base red E).extends_theta
    (T_base red E).extends_theta (splitGr red) (splitGr (red.extendField E))
    (splitGr_scalar red E) z
  exact (congrArg p.tate.equiv he).trans (p.viaSplitting _)

theorem bar_chart (z : E ⊗[K] (BarH red).Gr) :
    (extChart red p).iso.equiv
      (Algebra.TensorProduct.map (AlgHom.id E E) (barGr red).toAlgHom z) =
      (barChart red p).iso.equiv z := by
  have he := tensor_square (BarH_base red E).extends_theta
    (H_base red E).extends_theta (barGr red) (barGr (red.extendField E))
    (barGr_scalar red E) z
  exact (congrArg p.ext.equiv he).trans (p.viaBar _)

end
end PhaseTwo.WeightBlock
