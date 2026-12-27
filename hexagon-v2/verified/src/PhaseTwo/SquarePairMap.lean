import PhaseTwo.SquarePairAction
import PhaseTwo.AB

/-! # Naturality in the group, including inseparable central isogenies -/
namespace PhaseTwo.SquarePair
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.Extension.TangentAndRees
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 750000
variable {K A : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] {G : AffineGroup K A} (red : G.Reductive)
open CharTwo.AstraSprint.Levi
variable {B : Type} [CommRing B] [Algebra K B] [Algebra.FiniteType K B]
  {H : AffineGroup K B} (redH : H.Reductive) (f : H.Hom G)
variable {R : Type} [CommRing R] [Algebra K R]

def Matches : Prop := ∀ a, f.pullT (splitting red a) = splitting redH (f.pullExt a)

theorem matches_central (h : CentralIsogeny f) : Matches red redH f := theoremA_central redH red f h

theorem matches_levi (h : IsLevi (f.scalarExtension (AlgebraicClosure K))) : Matches red redH f :=
  splitting_levi redH red f h

theorem onCone_natural (a : G.FirstExt) : f.pullN (onCone red a) = onCone redH (f.pullExt a) :=
  (congrArg Subtype.val (redH.extEvaluation_natural red f a)).symm

variable {red redH f}

theorem Matches.onGroup_natural (h : Matches red redH f) (a : G.FirstExt) :
    f.pullI (onGroup red a) = onGroup redH (f.pullExt a) := by
  change f.pullI (G.evalT (splitting red a)) = H.evalT (splitting redH (f.pullExt a))
  rw [← f.evalT_natural,h a]

theorem fromCone_natural (red : G.Reductive) (redH : H.Reductive) (f : H.Hom G) (a : G.Cone) :
    f.pullExt (fromCone red a) = fromCone redH (f.pullN a) := by
  apply cone_injective redH
  rw [← onCone_natural red,cone_lift,cone_lift,map_pow]

theorem Matches.fromGroup_natural (h : Matches red redH f) (b : G.Involutions) :
    f.pullExt (fromGroup red b) = fromGroup redH (f.pullI b) := by
  apply group_injective redH
  rw [← h.onGroup_natural,group_lift,group_lift,map_pow]

theorem Matches.forward_natural (h : Matches red redH f) (b : G.Involutions) :
    f.pullN (forward red b) = forward redH (f.pullI b) := by
  rw [forward_apply,forward_apply,onCone_natural red redH,h.fromGroup_natural]

theorem Matches.backward_natural (h : Matches red redH f) (a : G.Cone) :
    f.pullI (backward red a) = backward redH (f.pullN a) := by
  rw [backward_apply,backward_apply,h.onGroup_natural,fromCone_natural]

theorem Paired.pull {x : H.Cone →ₐ[K] R} {y : H.Involutions →ₐ[K] R}
    (e : Paired redH x y) (h : Matches red redH f) :
    Paired red (x.comp f.pullN) (y.comp f.pullI) := by
  intro a
  rw [AlgHom.comp_apply,AlgHom.comp_apply,onCone_natural red redH,h.onGroup_natural,e]

variable [IsReduced R] [PerfectRing R 2]

theorem Matches.points_natural (h : Matches red redH f) (x : H.Cone →ₐ[K] R) :
    points red R (x.comp f.pullN) = (points redH R x).comp f.pullI :=
  (points_iff red _ _).mpr ((paired redH x).pull h)

theorem Matches.points_symm_natural (h : Matches red redH f) (y : H.Involutions →ₐ[K] R) :
    (points red R).symm (y.comp f.pullI) = ((points redH R).symm y).comp f.pullN :=
  (paired_symm red _).left ((paired_symm redH y).pull h)

end
end PhaseTwo.SquarePair
