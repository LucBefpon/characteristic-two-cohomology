import PhaseTwo.FrobeniusActionExtension
import CharTwo.TowerBar

/-! # Coherence of the Frobenius comparison through towers of fields -/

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

omit [CharP K 2] [CharP L 2] in
theorem scalar_comp {J : AffineGroup K R} (f : G.Hom H) (g : H.Hom J) :
    (g.comp f).scalarExtension L = (g.scalarExtension L).comp (f.scalarExtension L) := by
  apply Hom.ext
  apply Scalar.ext L
  intro y
  rw [Hom.scalarExtension_pull,Hom.comp_pull,Hom.comp_pull,
    Hom.scalarExtension_pull,Hom.scalarExtension_pull]

variable (M : Type) [Field M] [Algebra K M] [Algebra L M] [IsScalarTower K L M]
    [CharP M 2] [Algebra.FiniteType K A]

theorem baseIso_tower (s : G.Smooth) :
    (G.frobeniusTwist.towerIso L M).hom.comp (baseIso (G := G) M s).hom =
      ((baseIso (G := G) L s).hom.scalarExtension M).comp
        ((baseIso (G := G.extendField L) M (s.extendField L)).hom.comp
          (G.towerIso L M).hom.frobeniusTwist) := by
  apply cancel (G.extendField M).relativeFrobenius
    ((G.extendField M).relativeFrobenius_injective (s.extendField M))
  change (G.frobeniusTwist.towerIso L M).hom.comp
      ((baseIso (G := G) M s).hom.comp (G.extendField M).relativeFrobenius) =
    ((baseIso (G := G) L s).hom.scalarExtension M).comp
      ((baseIso (G := G.extendField L) M (s.extendField L)).hom.comp
        ((G.towerIso L M).hom.frobeniusTwist.comp (G.extendField M).relativeFrobenius))
  rw [baseIso_comp,Hom.frobeniusTwist_comp_relativeFrobenius]
  change _ = (((baseIso (G := G) L s).hom.scalarExtension M).comp
    ((baseIso (G := G.extendField L) M (s.extendField L)).hom.comp
      ((G.extendField L).extendField M).relativeFrobenius)).comp (G.towerIso L M).hom
  rw [baseIso_comp,← scalar_comp,baseIso_comp]
  exact (G.tower_natural L M G.relativeFrobenius).symm

end PhaseTwo.FrobeniusAction
