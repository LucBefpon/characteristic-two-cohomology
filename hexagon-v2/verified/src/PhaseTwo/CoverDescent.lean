import PhaseTwo.CoverOperations
import PhaseTwo.DerivedCoverDescent

/-!
# Descent of an étale simply connected cover

The construction includes an isomorphism over the original target.
Neither perfectness of K nor a separable model of the group is assumed.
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
theorem descend [Normal K L] [IsAlgClosed L] [CharP L 2] [Algebra.FiniteType L B]
    (hπ : SchemeCover π) (hp : Etale.Certificate π.pull) :
    ∃ (R : Type) (_ : CommRing R) (_ : Algebra K R) (_ : Algebra.FiniteType K R)
      (X : AffineGroup K R) (p : X.Hom H), ∃ e : Y.Isomorphism (X.extendField L),
        (p.scalarExtension L).comp e.hom = π := by
  let : Algebra K B := Algebra.compHom B (algebraMap K L)
  let : IsScalarTower K L B := IsScalarTower.of_algebraMap_eq fun _ => rfl
  obtain ⟨d⟩ := datum hπ hp
  have u := d.hopf hπ hp
  exact ⟨d.fixed,inferInstance,inferInstance,CoverHopf.finite_type u.extends_,u.descend⟩

theorem descent [CharP K 2] (H : AffineGroup K A) : DerivedCover.Descent H := by
  intro B _ _ _ Y π hπ hp
  exact descend hπ hp

end
end PhaseTwo.CoverField
