import PhaseTwo.DerivedCoverDef

/-! # Semilinear lifts to a central cover -/

namespace PhaseTwo.CoverTwist
noncomputable section
open CharTwo CharTwo.AffineGroup
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 700000

variable {K L : Type} [Field K] [Field L] [Algebra K L]
    {A B : Type} [CommRing A] [Algebra K A] [CommRing B] [Algebra L B]
    [Algebra K B] [IsScalarTower K L B]
    {H : AffineGroup K A} {Y : AffineGroup L B}
    {π : Y.Hom (H.extendField L)}


/-- A semilinear transformation of the cover over the scalar action on H.
The point automorphism records compatibility with the group law. -/
structure Lift (π : Y.Hom (H.extendField L)) (σ : L ≃ₐ[K] L) where
  auto : B ≃ₐ[K] B
  scalar : ∀ c : L, auto (algebraMap L B c) = algebraMap L B (σ c)
  base : ∀ a : A, auto (π.pull (1 ⊗ₜ[K] a)) = π.pull (1 ⊗ₜ[K] a)
  counit : ∀ b : B, Y.ε (auto b) = σ (Y.ε b)
  points : Y.Point L ≃* Y.Point L
  eval : ∀ (x : Y.Point L) (b : B), (points x).eval (auto b) = σ (x.eval b)

/-- The uniqueness of a simply connected cover, used only to produce
an isomorphism from the original cover to its conjugate. -/
def UniqueCover (π : Y.Hom (H.extendField L)) : Prop :=
  ∀ {C : Type} [CommRing C] [Algebra L C] [Algebra.FiniteType L C]
    {Z : AffineGroup L C} (ρ : Z.Hom (H.extendField L)), DerivedCover.SchemeCover ρ →
      ∃ e : Y.Isomorphism Z, ρ.comp e.hom = π


end
end PhaseTwo.CoverTwist
