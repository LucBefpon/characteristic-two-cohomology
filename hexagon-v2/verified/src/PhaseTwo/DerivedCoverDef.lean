import CharTwo.CentralIsogeny
import CharTwo.ChangeCoordinates

/-!
# Simply connected central covers of connected reductive groups

The simply connected source is tested against all finite-type
connected reductive central covers in the category of affine groups.
This condition is used over an algebraically closed base field.
-/
namespace PhaseTwo.DerivedCover
noncomputable section
open CharTwo CharTwo.AffineGroup
set_option autoImplicit false

variable {K A B : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    {G : AffineGroup K A} {L : AffineGroup K B}

def SimplyConnected (L : AffineGroup K B) : Prop :=
  ∀ ⦃U : Type⦄ [CommRing U] [Algebra K U] [Algebra.FiniteType K U]
    ⦃Y : AffineGroup K U⦄ (ρ : Y.Hom L), Y.Reductive → CentralIsogeny ρ →
      ∃ e : Y.Isomorphism L, e.hom = ρ

structure SchemeCover (π : L.Hom G) : Prop where
  reductive : L.Reductive
  isogeny : CentralIsogeny π
  simply : SimplyConnected L

end
end PhaseTwo.DerivedCover

