import PhaseTwo.PointField

/-! # Comparing partner fields inside the algebraic closure -/
namespace PhaseTwo.PointField
noncomputable section
open CharTwo CharTwo.AffineGroup SquarePair
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 800000
variable {K A : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] {G : AffineGroup K A} (red : G.Reductive)
variable {F : Type} [Field F] [Algebra K F] [CharP F 2]
variable (L : Type) [Field L] [Algebra F L] [Algebra K L] [IsScalarTower K F L]

section Forward
variable (x : G.Cone →ₐ[K] F)

theorem forward_minimal (E : IntermediateField F (AlgebraicClosure F)) :
    forwardField red x ≤ E ↔ ∀ b, ∃ z : E, z^2 = algebraMap F E (x (forward red b)) := by
  let : Algebra.FiniteType K G.Involutions := Algebra.FiniteType.of_surjective _ (Inversion.restrict_surjective G.σ)
  let := Algebra.compHom E (algebraMap K F)
  let := IsScalarTower.of_compHom K F E
  exact (SquareField.minimal _ E).trans (test (K := K) (x.toRingHom.comp (forward red))
    (fun c => by
      change x (forward red _) = _
      rw [forward_scalar,map_pow,AlgHom.commutes]) E)

theorem forward_separable [Algebra.IsSeparable F L] :
    (∃! y, Paired red ((IsScalarTower.toAlgHom K F L).comp x) y) ↔ ∃! y, Paired red x y := by
  rw [← forward_test,← forward_trivial,forwardField,SquareField.trivial_iff]
  exact SquareField.separable _ L

theorem forward_least (x : G.Cone →ₐ[K] K) (E : IntermediateField K (AlgebraicClosure K)) :
    forwardField red x ≤ E ↔ ∃! y, Paired red ((Algebra.ofId K E).comp x) y :=
  (SquareField.minimal _ E).trans (forward_test red E x)

end Forward

section Backward
variable (x : G.Involutions →ₐ[K] F)

theorem backward_minimal (E : IntermediateField F (AlgebraicClosure F)) :
    backwardField red x ≤ E ↔ ∀ b, ∃ z : E, z^2 = algebraMap F E (x (backward red b)) := by
  let : Algebra.FiniteType K G.Cone := Algebra.FiniteType.of_surjective _ (G.polyD.restrict_surjective)
  let := Algebra.compHom E (algebraMap K F)
  let := IsScalarTower.of_compHom K F E
  exact (SquareField.minimal _ E).trans (test (K := K) (x.toRingHom.comp (backward red))
    (fun c => by
      change x (backward red _) = _
      rw [backward_scalar,map_pow,AlgHom.commutes]) E)

theorem backward_separable [Algebra.IsSeparable F L] :
    (∃! y, Paired red y ((IsScalarTower.toAlgHom K F L).comp x)) ↔ ∃! y, Paired red y x := by
  rw [← backward_test,← backward_trivial,backwardField,SquareField.trivial_iff]
  exact SquareField.separable _ L

theorem backward_least (x : G.Involutions →ₐ[K] K) (E : IntermediateField K (AlgebraicClosure K)) :
    backwardField red x ≤ E ↔ ∃! y, Paired red y ((Algebra.ofId K E).comp x) :=
  (SquareField.minimal _ E).trans (backward_test red E x)

end Backward

end
end PhaseTwo.PointField
