import PhaseTwo.CoverRegularDatum
import PhaseTwo.CoverPerfect

/-!
# Descent of a simply connected cover with perfect geometric point group

The kernel may be infinitesimal. Multiplicativity on the full tensor
product supplies the descent of the Hopf operations as well as the
isomorphism over the original target.
-/
namespace PhaseTwo.CoverField
noncomputable section
open CharTwo CharTwo.AffineGroup CoverTwist DerivedCover
open scoped TensorProduct
open Algebra.TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 750000

variable {K L : Type} [Field K] [Field L] [Algebra K L]
    {A B : Type} [CommRing A] [Algebra K A] [CommRing B] [Algebra L B]
    [Algebra K B] [IsScalarTower K L B]
    {H : AffineGroup K A} {Y : AffineGroup L B}
    {π : Y.Hom (H.extendField L)} {σ τ : L ≃ₐ[K] L}

omit [Algebra K B] [IsScalarTower K L B] in
theorem descend_perfect [Normal K L] [IsAlgClosed L] [CharP L 2]
    [Algebra.FiniteType L B] [Algebra.FiniteType K A]
    (hπ : SchemeCover π) (hx : _root_.commutator (Y.Point L) = ⊤) :
    ∃ (R : Type) (_ : CommRing R) (_ : Algebra K R) (_ : Algebra.FiniteType K R)
      (X : AffineGroup K R) (p : X.Hom H), ∃ e : Y.Isomorphism (X.extendField L),
        (p.scalarExtension L).comp e.hom = π := by
  let : Algebra K B := Algebra.compHom B (algebraMap K L)
  let : IsScalarTower K L B := IsScalarTower.of_algebraMap_eq fun _ => rfl
  obtain ⟨d,hm⟩ := perfect_datum hπ hx
  have u := d.perfect_hopf hπ hx hm
  exact ⟨d.fixed,inferInstance,inferInstance,CoverHopf.finite_type u.extends_,u.descend⟩

end
end PhaseTwo.CoverField
