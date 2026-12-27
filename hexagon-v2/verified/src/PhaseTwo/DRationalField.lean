import PhaseTwo.SquarePairFailure

/-!
# Dominance, regularity and field of definition for Theorem D

The dominant maps use all test algebras on a nonempty principal open.
The canonical correspondence on fields is defined by equality on
infinitesimal invariants. Rationality on either generic point already
forces the absolute root and covering condition.
-/
namespace PhaseTwo
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.Extension.TangentAndRees
open CharTwo.ExtensionA204.IntegrationDischarge CharTwo.ExtensionA204.ChowObstruction
open SquarePair
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 1000000
variable {K A : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] {G : AffineGroup K A} (red : G.Reductive)

theorem theoremD_rational_field :
    letI := (domains red).1
    letI := (domains red).2
    List.TFAE [
      DerivedCover.Absolute red,
      HasDominantEquivariantRationalMapSymm red,
      DominantEquivariantRationalMap (G.involutionAction red.smooth) (G.coneAction red.smooth),
      DominantEquivariantRationalMap (G.coneAction red.smooth) (G.involutionAction red.smooth),
      ∃! e : G.Involutions ≃ₐ[K] G.Cone, Paired red (AlgHom.id K G.Cone) e.toAlgHom,
      ∃! e, Ground.GeometricIntegration red (AlgebraicClosure K) e,
      AbstractVarietyIso K G,
      StableAbstractVarietyIso K G,
      A1Contractible K G.Involutions,
      AllForward red,
      AllBackward red,
      FieldsForward red,
      FieldsBackward red,
      ∃! y, Paired red (generic K G.Cone) y,
      ∃! x, Paired red x (generic K G.Involutions),
      ∀ b, ∃ z, z^2 = forward red b,
      ∀ a, ∃ z, z^2 = backward red a,
      ∀ b, ∃ z : FractionRing G.Cone, z^2 = algebraMap G.Cone _ (forward red b),
      ∀ a, ∃ z : FractionRing G.Involutions, z^2 = algebraMap G.Involutions _ (backward red a)] := by
  let := (domains red).1
  let := (domains red).2
  tfae_have 2 ↔ 1 := dominant_iff red
  tfae_have 3 ↔ 1 := dominant_forward_iff red
  tfae_have 4 ↔ 1 := dominant_backward_iff red
  tfae_have 1 → 5 := pair_iso red
  tfae_have 5 → 7 := fun h => ⟨h.exists.choose⟩
  tfae_have 6 ↔ 1 := (theoremD_scheme_field red).out 5 1
  tfae_have 7 ↔ 1 := (theoremD_scheme_field red).out 2 1
  tfae_have 8 ↔ 1 := (theoremD_scheme_field red).out 3 1
  tfae_have 9 ↔ 1 := (theoremD_scheme_field red).out 4 1
  tfae_have 10 ↔ 1 := all_forward_iff red
  tfae_have 11 ↔ 1 := all_backward_iff red
  tfae_have 12 ↔ 1 := fields_forward_iff red
  tfae_have 13 ↔ 1 := fields_backward_iff red
  tfae_have 14 ↔ 1 := forward_generic_iff red
  tfae_have 15 ↔ 1 := backward_generic_iff red
  tfae_have 16 ↔ 1 := forward_ring_squares red
  tfae_have 17 ↔ 1 := backward_ring_squares red
  tfae_have 18 ↔ 1 := forward_field_squares red
  tfae_have 19 ↔ 1 := backward_field_squares red
  tfae_finish

end
end PhaseTwo
