import PhaseTwo.DerivedCoverDef
import PhaseTwo.Etale

/-!
# Descent statement for an étale central cover
-/
namespace PhaseTwo.DerivedCover
noncomputable section
open CharTwo CharTwo.AffineGroup
set_option autoImplicit false
set_option maxHeartbeats 690000

variable {K A I : Type} [Field K] [CommRing A] [Algebra K A]
  {G : AffineGroup K A}

/-- A geometric étale simply connected cover is obtained by extension of
scalars from a group and a covering morphism over the ground field. -/
def Descent (H : AffineGroup K A) : Prop :=
  ∀ {B : Type} [CommRing B] [Algebra (AlgebraicClosure K) B]
    [Algebra.FiniteType (AlgebraicClosure K) B]
    {Y : AffineGroup (AlgebraicClosure K) B}
    (π : Y.Hom (H.extendField (AlgebraicClosure K))), SchemeCover π → Etale.Certificate π.pull →
    ∃ (R : Type) (_ : CommRing R) (_ : Algebra K R) (_ : Algebra.FiniteType K R)
      (X : AffineGroup K R) (p : X.Hom H),
      ∃ e : Y.Isomorphism (X.extendField (AlgebraicClosure K)),
        (p.scalarExtension (AlgebraicClosure K)).comp e.hom = π

end
end PhaseTwo.DerivedCover

