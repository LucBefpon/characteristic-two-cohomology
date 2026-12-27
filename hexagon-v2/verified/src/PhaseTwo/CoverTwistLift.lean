import PhaseTwo.CoverTwistCompose
import PhaseTwo.CoverTwistSimple

/-! # Lifting the action of every scalar automorphism to the cover -/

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
    [Algebra.FiniteType L B]


omit [Algebra K B] [IsScalarTower K L B] in
/-- A semilinear isomorphism of the coordinate ring, preserving products
on every test algebra and covering the natural action on H after extension. -/
theorem exists_transport (hπ : DerivedCover.SchemeCover π)
    (huniq : UniqueCover π) (σ : L ≃ₐ[K] L) :
    ∃ u : Transport σ Y Y, ∀ a : L ⊗[K] A,
      u.ring (π.pull a) = π.pull (coefficients σ A a) := by
  let t := Turn.transport σ Y
  let s := baseAction H σ
  let := Turn.finite_type σ.symm B
  obtain ⟨i,hi⟩ := huniq (t.map s π) (t.cover s hπ)
  refine ⟨t.change i,fun a => ?_⟩
  change i.hom.pull (t.ring (π.pull a)) = π.pull (s.ring a)
  rw [← t.map_pull s π,← Hom.comp_pull,hi]

/-- Every automorphism of L over K lifts to Y, compatibly with π. -/
theorem exists_lift (hπ : DerivedCover.SchemeCover π)
    (huniq : UniqueCover π) (σ : L ≃ₐ[K] L) : Nonempty (Lift π σ) := by
  obtain ⟨u,hu⟩ := exists_transport hπ huniq σ
  refine ⟨u.toLift π (fun a => ?_)⟩
  rw [hu,coefficients_base]


end
end PhaseTwo.CoverTwist
