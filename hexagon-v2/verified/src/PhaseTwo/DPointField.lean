import PhaseTwo.LineFieldOrbit

/-! # Minimal fields for integration, from a single point to both generic points -/
namespace PhaseTwo
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.Extension.TangentAndRees
open CharTwo.ExtensionA204.IntegrationDischarge CharTwo.ExtensionA204.ChowObstruction
open SquarePair
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 1000000
open CharTwo.AstraSprint.Lines LineField PointField
variable {K A : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] {G : AffineGroup K A} (red : G.Reductive)

theorem theoremD_point_fields (x : Null G) :
    LineField.field red x = (⨆ t : K, forwardField red (atNull (scale x t))) ∧
    (∀ g : G.Point K, LineField.field red (tr x g) = LineField.field red x) ∧
    (∀ t : K, t ≠ 0 → LineField.field red (scale x t) = LineField.field red x) ∧
    ((∀ t : K, ∃! y, Paired red (atNull (scale x t)) y) ↔ ∃! φ, Canonical red x φ) ∧
    ∀ E : IntermediateField K (AlgebraicClosure K),
      (∃! ψ, Canonical (red.extendField E) (extendNull red E x) ψ) ↔
        ∀ t : K, ∃! y, Paired red ((Algebra.ofId K E).comp (atNull (scale x t))) y :=
  ⟨field_join red x,field_translate red x,field_scale red x,all_points_iff red x,valuewise red x⟩

theorem theoremD_generic_fields :
    letI := (domains red).1
    letI := (domains red).2
    letI := charP_of_injective_algebraMap (algebraMap K (FractionRing G.Cone)).injective 2
    letI := charP_of_injective_algebraMap (algebraMap K (FractionRing G.Involutions)).injective 2
    List.TFAE [
      DerivedCover.Absolute red,
      LinesEverywhere red,
      forwardField red (generic K G.Cone) = ⊥,
      backwardField red (generic K G.Involutions) = ⊥,
      FieldsForward red, FieldsBackward red,
      HasDominantEquivariantRationalMapSymm red] := by
  let := (domains red).1
  let := (domains red).2
  let := charP_of_injective_algebraMap (algebraMap K (FractionRing G.Cone)).injective 2
  let := charP_of_injective_algebraMap (algebraMap K (FractionRing G.Involutions)).injective 2
  tfae_have 2 ↔ 1 := lines_iff red
  tfae_have 3 ↔ 1 := generic_field_forward red
  tfae_have 4 ↔ 1 := generic_field_backward red
  tfae_have 5 ↔ 1 := fields_forward_iff red
  tfae_have 6 ↔ 1 := fields_backward_iff red
  tfae_have 7 ↔ 1 := dominant_iff red
  tfae_finish

end
end PhaseTwo
