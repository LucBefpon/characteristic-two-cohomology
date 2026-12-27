import PhaseTwo.CoverHopfIsomorphism
import PhaseTwo.CoverHopfFinite

/-! # Effective descent of affine groups and a specified homomorphism -/

namespace PhaseTwo.CoverHopf
noncomputable section
open CharTwo CharTwo.AffineGroup
open Algebra.TensorProduct
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 700000

variable {K L : Type} [Field K] [Field L] [Algebra K L]
    {A B R : Type} [CommRing A] [Algebra K A] [CommRing B] [Algebra L B]
    [Algebra K B] [IsScalarTower K L B] [CommRing R] [Algebra K R]
    {H : AffineGroup K A} {Y : AffineGroup L B}
    {π : Y.Hom (H.extendField L)} {i : R →ₐ[K] B}


namespace Data

/-- The chosen isomorphism realizes exactly the input map on coordinates. -/
theorem descend_with_pull (d : Data π i) :
    ∃ X : AffineGroup K R, ∃ p : X.Hom H, ∃ e : Y.Isomorphism (X.extendField L),
      (p.scalarExtension L).comp e.hom = π ∧
      (∀ r : R, e.hom.pull (1 ⊗ₜ[K] r) = i r) ∧
      (∀ a : A, i (p.pull a) = π.pull (1 ⊗ₜ[K] a)) :=
  ⟨d.group,d.cover,d.iso,d.commute,d.iso_pull,d.cover_pull⟩

theorem descend (d : Data π i) :
    ∃ X : AffineGroup K R, ∃ p : X.Hom H, ∃ e : Y.Isomorphism (X.extendField L),
      (p.scalarExtension L).comp e.hom = π :=
  ⟨d.group,d.cover,d.iso,d.commute⟩

end Data


end
end PhaseTwo.CoverHopf
