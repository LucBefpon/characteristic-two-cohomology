import PhaseTwo.HeightBigradedProjection
import PhaseTwo.ABDegreeCohomology
import PhaseTwo.HeightFunctor

/-! # Compatible intrinsic height projectors for the three realizations -/

namespace PhaseTwo.HeightBigraded
noncomputable section
open CharTwo CharTwo.Lattice CharTwo.AffineGroup CharTwo.AffineGroup.Flag
open CharTwo.AstraSprint.Levi CharTwo.AffineGroup.Flag.Data
open _root_.PhaseTwo.HeightLevi _root_.PhaseTwo.HeightImage
set_option autoImplicit false
set_option maxHeartbeats 750000

variable {K A B : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    {H : AffineGroup K A} {G : AffineGroup K B} {F : H.Flag} {P : G.Flag}
    {ι : H.Hom G} {e : F.P ≃ₗ[ℤ] P.P}


open CharTwo.Extension.ConstantRees CharTwo.Extension.TangentAndRees
open HeightField CohomologyHeight ABReview

variable [CharP K 2] [Algebra.FiniteType K A] [Algebra.FiniteType K B]
    (redH : H.Reductive) (redG : G.Reductive) (hι : IsLevi (ι.scalarExtension (AlgebraicClosure K)))


def extractExt (q : ℕ) : Extraction (CohomologyHeight.H redG) (G.FirstExtq q) where
  proj := (firstExtNatGrading G).proj q
  filtered _ _ hx := map_height redG
    (show G.extAction.rep.Intertwines G.extAction.rep ((firstExtNatGrading G).proj q) from
      (Bar.FiniteGroup.intertwines_all _ _ _).mpr fun u y => (proj_action redG.smooth q u y).symm) hx
  fixes _ hx := proj_of_degree hx
  mem := extInternal_proj_mem_FirstExtq q

def extractT (q : ℕ) : Extraction (T redG) (tatePiece redG q) := by
  refine (extractExt redG q).transfer (splitting redG) (forward redG) (backward redG) ?_
  intro x
  refine ⟨?_,fun hx => ⟨x,hx,rfl⟩⟩
  rintro ⟨y,hy,h⟩
  exact (splitting redG).injective h ▸ hy

def extractH (q : ℕ) : Extraction (BarH redG) (G.Hq q) := by
  refine (extractExt redG q).transfer G.barExt.symm (bar_backward redG) (bar_forward redG) ?_
  intro x
  rw [← G.barExt_mem_iff q,G.barExt.apply_symm_apply]

theorem natural_Ext (q : ℕ) (x : G.FirstExt) :
    ι.pullExt ((extractExt redG q).proj x) = (extractExt redH q).proj (ι.pullExt x) :=
  ABDegree.pull_projector ι q (Untwist.of K _ x)

include hι in
theorem natural_T (q : ℕ) (x : G.T) :
    ι.pullT ((extractT redG q).proj x) = (extractT redH q).proj (ι.pullT x) := by
  obtain ⟨y,rfl⟩ := (splitting redG).surjective x
  change ι.pullT (splitting redG ((extractExt redG q).proj
      ((splitting redG).symm (splitting redG y)))) =
    splitting redH ((extractExt redH q).proj ((splitting redH).symm (ι.pullT (splitting redG y))))
  rw [AlgEquiv.symm_apply_apply,_root_.PhaseTwo.splitting_levi redH redG ι hι,
    _root_.PhaseTwo.splitting_levi redH redG ι hι,AlgEquiv.symm_apply_apply,
    natural_Ext redH redG]

theorem natural_H (q : ℕ) (x : G.H) :
    ι.pullH ((extractH redG q).proj x) = (extractH redH q).proj (ι.pullH x) := by
  apply H.barExt.injective
  change H.barExt (ι.pullH (G.barExt.symm ((extractExt redG q).proj (G.barExt x)))) =
    H.barExt (H.barExt.symm ((extractExt redH q).proj (H.barExt (ι.pullH x))))
  rw [← ι.pullExt_barExt,AlgEquiv.apply_symm_apply,AlgEquiv.apply_symm_apply,
    natural_Ext redH redG,ι.pullExt_barExt]

end
end PhaseTwo.HeightBigraded
