import PhaseTwo.GroundCharacterDef
import PhaseTwo.UpperFieldEquiv
import PhaseTwo.ABDimensionForms
import PhaseTwo.FrobeniusActionRings

/-! # Characters of corresponding subspaces under equivariant algebra isomorphisms -/
namespace PhaseTwo.GroundCharacter
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.Lattice CharTwo.AffineGroup.Flag.Data
open UpperField HeightField HeightKernel FrobeniusAction GroundSection
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 650000
variable {K A R : Type} [Field K] [CommRing A] [Algebra K A]
    [CommRing R] [Algebra K R] {G : AffineGroup K A}
variable {r : ℕ} (σ : (splitTorus K r).Hom G)
    {S : Type} [CommRing S] [Algebra K S]
    {P : Submodule K R} {Q : Submodule K S}
    {X : G.AlgebraAction R} {Y : G.AlgebraAction S}
    {e : R ≃ₐ[K] S} (hg : RationalIso X Y e) (he : P.map e.toLinearMap = Q)

include hg he

theorem image (a : Lattice r) : (P ⊓ space σ X a).map e.toLinearMap = Q ⊓ space σ Y a := by
  rw [← he]
  apply Submodule.ext
  intro y
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact ⟨⟨x,hx.1,rfl⟩,(iso_weight σ hg a x).mpr hx.2⟩
  rintro ⟨⟨x,hx,rfl⟩,hw⟩
  exact ⟨x,⟨hx,(iso_weight σ hg a x).mp hw⟩,rfl⟩

theorem by_iso (hp : Module.Finite K P) (hq : Module.Finite K Q) :
    characterOf σ X P hp = characterOf σ Y Q hq := by
  apply AddMonoidAlgebra.ext
  apply Finsupp.ext
  intro a
  let f := (Submodule.equivMapOfInjective e.toLinearMap e.injective
    (P ⊓ space σ X a)).trans (LinearEquiv.ofEq _ _ (image σ hg he a))
  rw [coeff,coeff,f.finrank_eq]

end
end PhaseTwo.GroundCharacter
