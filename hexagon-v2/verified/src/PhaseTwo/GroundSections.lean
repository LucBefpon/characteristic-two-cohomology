import PhaseTwo.GroundSectionExt

/-! # The three rational Cartan algebras using a common choice of sections

No upper subgroup, Borel model or perfectness assumption over K is required.
The torus chart is only needed to express the statement using individual labels.
-/
namespace PhaseTwo.GroundSection
noncomputable section
open CharTwo CharTwo.Lattice CharTwo.AffineGroup CharTwo.AffineGroup.Flag.Data
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 650000
variable {K A : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
  {G : AffineGroup K A} {L : Type} [Field L] [Algebra K L]
variable [CharP L 2] [IsAlgClosed L] {F : (G.extendField L).Flag} {d : F.Data}
open CohomologyHeight HeightGraded HeightField FrobeniusAction
variable [Algebra.FiniteType K A] (red : G.Reductive) (d : F.Data)
    {σ : (splitTorus K F.rank).Hom G.frobeniusTwist}

structure Presentations (red : G.Reductive) (d : F.Data) where
  ext : Isomorphism d (extActions red).grTwist (H red).grade (Hdegree red)
  tate : Isomorphism d (tateActions red).grTwist (T red).grade (Tdegree red)
  bar : Isomorphism d (barActions red).grTwist (BarH red).grade (Bdegree red)
  sameTate : tate.action = ext.action
  sameBar : bar.action = ext.action
  viaSplitting : ∀ z, tate.equiv (splitGr red z) = ext.equiv z
  viaBar : ∀ z, ext.equiv (barGr red z) = bar.equiv z

def presentationsOf (p : Isomorphism d (extActions red).grTwist (H red).grade (Hdegree red)) :
    Presentations red d where
  ext := p
  tate := p.pull (splitGr_coaction red).2.2.2.symm
    (fun m y => by rw [← splitGr_grade red,(splitGr red).apply_symm_apply])
    (fun q y => by rw [← splitGr_degree red,(splitGr red).apply_symm_apply])
  bar := p.pull (barGr_coaction red).2.2.2 (barGr_grade red) (barGr_degree red)
  sameTate := rfl
  sameBar := rfl
  viaSplitting z := congrArg p.equiv ((splitGr red).symm_apply_apply z)
  viaBar _ := rfl

theorem presentations (hs : UpperField.Matches F σ) :
    Nonempty (Presentations red d) :=
  (ext red d hs).map (presentationsOf red d)

end
end PhaseTwo.GroundSection
