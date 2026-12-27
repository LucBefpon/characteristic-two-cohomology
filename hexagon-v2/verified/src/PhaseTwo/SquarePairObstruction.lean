import PhaseTwo.SquarePairGenericBase

/-! # The absolute type obstruction already at either generic point -/
namespace PhaseTwo.SquarePair
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.Extension.TangentAndRees
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 750000
open Rep CharTwo.AffineGroup.AlgebraAction
open CharTwo.ExtensionA204.IntegrationDischarge
open CharTwo.AffineGroup.AlgebraAction
variable {K A : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] {G : AffineGroup K A} (red : G.Reductive)

theorem forward_generic_closed [IsAlgClosed K] [IsDomain G.Cone]
    {f : G.Involutions →ₐ[K] FractionRing G.Cone}
    (h : Paired red (generic K G.Cone) (f)) :
    DominantEquivariantRationalMap (G.involutionAction red.smooth) (G.coneAction red.smooth) := by
  let := (domains red).2
  let : Algebra.FiniteType K G.Involutions := Algebra.FiniteType.of_surjective _ (Inversion.restrict_surjective G.σ)
  exact dominant_of_field_rational (G.separating_of_smooth red.smooth) (forward_rational red h)

theorem absolute_of_forward_generic [IsDomain G.Cone]
    {f : G.Involutions →ₐ[K] FractionRing G.Cone}
    (h : Paired red (generic K G.Cone) (f)) : DerivedCover.Absolute red := by
  let L := AlgebraicClosure K
  let := (domains (red.extendField L)).1
  obtain ⟨y,hy⟩ := forward_generic_base red L h
  exact (absolute_closed_iff L red).mp (((theoremD (red.extendField L)).out 1 4).mp
    (Or.inl (forward_generic_closed _ hy)))

theorem backward_generic_closed [IsAlgClosed K] [IsDomain G.Involutions]
    {f : G.Cone →ₐ[K] FractionRing G.Involutions}
    (h : Paired red (f) (generic K G.Involutions)) :
    DominantEquivariantRationalMap (G.coneAction red.smooth) (G.involutionAction red.smooth) := by
  let := (domains red).1
  let : Algebra.FiniteType K G.Cone := Algebra.FiniteType.of_surjective _ (G.polyD.restrict_surjective)
  exact dominant_of_field_rational (G.separating_of_smooth red.smooth) (backward_rational red h)

theorem absolute_of_backward_generic [IsDomain G.Involutions]
    {f : G.Cone →ₐ[K] FractionRing G.Involutions}
    (h : Paired red (f) (generic K G.Involutions)) : DerivedCover.Absolute red := by
  let L := AlgebraicClosure K
  let := (domains (red.extendField L)).2
  obtain ⟨y,hy⟩ := backward_generic_base red L h
  exact (absolute_closed_iff L red).mp (((theoremD (red.extendField L)).out 1 4).mp
    (Or.inr (backward_generic_closed _ hy)))

end
end PhaseTwo.SquarePair
