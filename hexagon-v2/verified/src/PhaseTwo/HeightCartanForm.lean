import PhaseTwo.HeightCartanTriple
import PhaseTwo.HeightCartanBase

/-! # Forms of the Cartan algebra over an arbitrary ground field -/
namespace PhaseTwo.CohomologyHeight
noncomputable section
open CharTwo CharTwo.AffineGroup HeightField HeightGraded FrobeniusAction
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 850000

variable {K A : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
  [Algebra.FiniteType K A] {G : AffineGroup K A}

variable {L : Type} [Field L] [Algebra K L] [CharP L 2] [IsAlgClosed L]
  {F : (G.extendField L).Flag} (red : G.Reductive) (d : F.Data)

abbrev extModel := Presentation (red.extendField L).smooth d (action L (extActions red).gr)
    (fun m => ((H red).grade m).baseChange L) (fun i => (Hdegree red i).baseChange L)

def extForm (t : Triple (red.extendField L) d) : extModel red d :=
  basePresentation (H_base red L).extends_theta red.smooth (extActions red).grFactor
    ((H_base red L).theta_coaction (G.scalarExt_coaction L)
      (extActions red).onGr (extActions (red.extendField L)).onGr)
    (H_base red L).grade (Hdegree_base red L) t.ext

theorem extForm_eval (t : Triple (red.extendField L) d) (z : L ⊗[K] (H red).Gr) :
    (extForm red d t).equiv (Untwist.of L _ z) =
      t.ext.equiv (Untwist.of L _ ((H_base red L).extends_theta.equiv z)) := rfl

abbrev tateModel := Presentation (red.extendField L).smooth d (action L (tateActions red).gr)
    (fun m => ((T red).grade m).baseChange L) (fun i => (Tdegree red i).baseChange L)

def tateForm (t : Triple (red.extendField L) d) : tateModel red d :=
  basePresentation (T_base red L).extends_theta red.smooth (tateActions red).grFactor
    ((T_base red L).theta_coaction (G.scalarT_coaction L)
      (tateActions red).onGr (tateActions (red.extendField L)).onGr)
    (T_base red L).grade (Tdegree_base red L) t.tate

theorem tateForm_eval (t : Triple (red.extendField L) d) (z : L ⊗[K] (T red).Gr) :
    (tateForm red d t).equiv (Untwist.of L _ z) =
      t.tate.equiv (Untwist.of L _ ((T_base red L).extends_theta.equiv z)) := rfl

abbrev barModel := Presentation (red.extendField L).smooth d (action L (barActions red).gr)
    (fun m => ((BarH red).grade m).baseChange L) (fun i => (Bdegree red i).baseChange L)

def barForm (t : Triple (red.extendField L) d) : barModel red d :=
  basePresentation (BarH_base red L).extends_theta red.smooth (barActions red).grFactor
    ((BarH_base red L).theta_coaction (G.scalarBarH_coaction L)
      (barActions red).onGr (barActions (red.extendField L)).onGr)
    (BarH_base red L).grade (Bdegree_base red L) t.bar

theorem barForm_eval (t : Triple (red.extendField L) d) (z : L ⊗[K] (BarH red).Gr) :
    (barForm red d t).equiv (Untwist.of L _ z) =
      t.bar.equiv (Untwist.of L _ ((BarH_base red L).extends_theta.equiv z)) := rfl

end
end PhaseTwo.CohomologyHeight
