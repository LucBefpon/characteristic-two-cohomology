import PhaseTwo.HeightCartan

/-! # The same Cartan presentation for all three rings over a geometric field -/
namespace PhaseTwo.CohomologyHeight
noncomputable section
open CharTwo CharTwo.AffineGroup HeightField HeightGraded FrobeniusAction
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 850000

variable {K A : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
  [Algebra.FiniteType K A] {G : AffineGroup K A}

variable [IsAlgClosed K] {F : G.Flag} (red : G.Reductive) (d : F.Data)

structure Triple (red : G.Reductive) (d : F.Data) where
  ext : Presentation red.smooth d (extActions red).gr (H red).grade (Hdegree red)
  tate : Presentation red.smooth d (tateActions red).gr (T red).grade (Tdegree red)
  bar : Presentation red.smooth d (barActions red).gr (BarH red).grade (Bdegree red)
  sameTate : tate.action = ext.action
  sameBar : bar.action = ext.action
  viaSplitting : ∀ z, tate.equiv (Untwist.equiv (splitGr red) z) = ext.equiv z
  viaBar : ∀ z, ext.equiv (Untwist.equiv (barGr red) z) = bar.equiv z

def tripleOf (u : Presentation red.smooth d (extActions red).gr (H red).grade (Hdegree red)) :
    Triple red d where
  ext := u
  tate := u.pull (factors (tateActions red).grFactor red.smooth)
    (splitGr_coaction red).2.1.symm
    (fun m y => by rw [← splitGr_grade red,(splitGr red).apply_symm_apply])
    (fun q y => by rw [← splitGr_degree red,(splitGr red).apply_symm_apply])
  bar := u.pull (factors (barActions red).grFactor red.smooth)
    (barGr_coaction red).2.1 (barGr_grade red) (barGr_degree red)
  sameTate := rfl
  sameBar := rfl
  viaSplitting z := congrArg u.equiv (congrArg (Untwist.of K _)
    ((splitGr red).symm_apply_apply z.val))
  viaBar _ := rfl

theorem triple_exists : Nonempty (Triple red d) :=
  (ext_presentation red d).map (tripleOf red d)

end
end PhaseTwo.CohomologyHeight
