import PhaseTwo.FrobeniusActionScalar
import CharTwo.BarFunctorMap

/-! # Naturality of the comparison between Frobenius twists -/

noncomputable section
namespace PhaseTwo.FrobeniusAction
open CharTwo CharTwo.AffineGroup
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 850000

variable {K A B R S : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
    [CommRing B] [Algebra K B] [CommRing R] [Algebra K R] [CommRing S] [Algebra K S]
    {G : AffineGroup K A} {H : AffineGroup K B}
variable (L : Type) [Field L] [Algebra K L] [CharP L 2]

theorem frobenius_natural (f : G.Hom H) (b : Relative.Twist K B) :
    G.relativeFrobenius.pull (f.frobeniusTwist.pull b) =
      f.pull (H.relativeFrobenius.pull b) :=
  congrArg (fun i : G.Hom H.frobeniusTwist => i.pull b) f.frobeniusTwist_comp_relativeFrobenius

variable [Algebra.FiniteType K A]

theorem baseIso_unique (s : G.Smooth)
    (f : (G.extendField L).frobeniusTwist.Hom (G.frobeniusTwist.extendField L))
    (h : f.comp (G.extendField L).relativeFrobenius = G.relativeFrobenius.scalarExtension L) :
    f = (baseIso (G := G) L s).hom :=
  cancel (G.extendField L).relativeFrobenius
    ((G.extendField L).relativeFrobenius_injective (s.extendField L))
    (h.trans (baseIso_comp (G := G) L s).symm)

theorem baseIso_point (s : G.Smooth) [Algebra L R] [IsScalarTower K L R]
    (x : (G.extendField L).Point R) :
    G.frobeniusTwist.restrictPoint L R
      ((baseIso (G := G) L s).hom.point ((G.extendField L).relativeFrobenius.point x)) =
      G.relativeFrobenius.point (G.restrictPoint L R x) := by
  rw [← G.relativeFrobenius.scalarExtension_point L x,← baseIso_comp (G := G) L s]
  rfl

theorem baseIso_natural [Algebra.FiniteType K B] (f : G.Hom H) (s : G.Smooth) (t : H.Smooth) :
    (baseIso (G := H) L t).hom.comp (f.scalarExtension L).frobeniusTwist =
      (f.frobeniusTwist.scalarExtension L).comp (baseIso (G := G) L s).hom := by
  apply Hom.ext
  apply AlgHom.ext
  intro x
  apply (G.extendField L).relativeFrobenius_injective (s.extendField L)
  rw [Hom.comp_pull,Hom.comp_pull,frobenius_natural,baseIso_pull,baseIso_pull]
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add,hx,hy]
  | tmul c b =>
    rw [Hom.scalarExtension_pull,Hom.scalarExtension_pull,
      Hom.scalarExtension_pull,Hom.scalarExtension_pull,frobenius_natural]

end PhaseTwo.FrobeniusAction
