import PhaseTwo.PointFieldTest
import PhaseTwo.SquarePairPerfect

/-! # The minimal field of the partner of an arbitrary field-valued point -/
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

def forwardSet : Set F :=
  letI : Algebra.FiniteType K G.Involutions := Algebra.FiniteType.of_surjective _ (Inversion.restrict_surjective G.σ)
  dataSet K (x.toRingHom.comp (forward red))

def forwardField := SquareField.generated (forwardSet red x)

theorem forward_finite : FiniteDimensional F (forwardField red x) := by
  let : Algebra.FiniteType K G.Involutions := Algebra.FiniteType.of_surjective _ (Inversion.restrict_surjective G.σ)
  exact SquareField.finite (data_finite (K := K) (x.toRingHom.comp (forward red)))

omit [CharP F 2] in
theorem forward_test :
    SquareField.HasRoots (forwardSet red x) L ↔ ∃! y, Paired red ((IsScalarTower.toAlgHom K F L).comp x) y := by
  let : Algebra.FiniteType K G.Involutions := Algebra.FiniteType.of_surjective _ (Inversion.restrict_surjective G.σ)
  rw [group_exists]
  exact test (K := K) (x.toRingHom.comp (forward red))
    (fun c => by
      change x (forward red _) = _
      rw [forward_scalar,map_pow,AlgHom.commutes]) L

theorem forward_universal :
    Nonempty (forwardField red x →ₐ[F] L) ↔ ∃! y, Paired red ((IsScalarTower.toAlgHom K F L).comp x) y :=
  (SquareField.universal _ L).trans (forward_test red L x)

theorem forward_trivial :
    forwardField red x = ⊥ ↔ ∃! y, Paired red x y := by
  let : Algebra.FiniteType K G.Involutions := Algebra.FiniteType.of_surjective _ (Inversion.restrict_surjective G.σ)
  rw [group_exists]
  exact (SquareField.trivial_iff _).trans (test_ground (K := K) (x.toRingHom.comp (forward red))
    (fun c => by
      change x (forward red _) = _
      rw [forward_scalar,map_pow,AlgHom.commutes]))

theorem forward_extension :
    ∃ E : IntermediateField F (AlgebraicClosure F), FiniteDimensional F E ∧
      IsPurelyInseparable F E ∧ (∀ z : E, z^2 ∈ Set.range (algebraMap F E)) ∧
      letI := Algebra.compHom E (algebraMap K F)
      letI := IsScalarTower.of_compHom K F E
      ∃! y, Paired red ((IsScalarTower.toAlgHom K F E).comp x) y := by
  refine ⟨forwardField red x,forward_finite red x,SquareField.purely_inseparable _,
    SquareField.exponent _,?_⟩
  let := Algebra.compHom (forwardField red x) (algebraMap K F)
  let := IsScalarTower.of_compHom K F (forwardField red x)
  exact (forward_universal red _ x).mp ⟨AlgHom.id F _⟩

end Forward

section Backward
variable (x : G.Involutions →ₐ[K] F)

def backwardSet : Set F :=
  letI : Algebra.FiniteType K G.Cone := Algebra.FiniteType.of_surjective _ (G.polyD.restrict_surjective)
  dataSet K (x.toRingHom.comp (backward red))

def backwardField := SquareField.generated (backwardSet red x)

theorem backward_finite : FiniteDimensional F (backwardField red x) := by
  let : Algebra.FiniteType K G.Cone := Algebra.FiniteType.of_surjective _ (G.polyD.restrict_surjective)
  exact SquareField.finite (data_finite (K := K) (x.toRingHom.comp (backward red)))

omit [CharP F 2] in
theorem backward_test :
    SquareField.HasRoots (backwardSet red x) L ↔ ∃! y, Paired red y ((IsScalarTower.toAlgHom K F L).comp x) := by
  let : Algebra.FiniteType K G.Cone := Algebra.FiniteType.of_surjective _ (G.polyD.restrict_surjective)
  rw [cone_exists]
  exact test (K := K) (x.toRingHom.comp (backward red))
    (fun c => by
      change x (backward red _) = _
      rw [backward_scalar,map_pow,AlgHom.commutes]) L

theorem backward_universal :
    Nonempty (backwardField red x →ₐ[F] L) ↔ ∃! y, Paired red y ((IsScalarTower.toAlgHom K F L).comp x) :=
  (SquareField.universal _ L).trans (backward_test red L x)

theorem backward_trivial :
    backwardField red x = ⊥ ↔ ∃! y, Paired red y x := by
  let : Algebra.FiniteType K G.Cone := Algebra.FiniteType.of_surjective _ (G.polyD.restrict_surjective)
  rw [cone_exists]
  exact (SquareField.trivial_iff _).trans (test_ground (K := K) (x.toRingHom.comp (backward red))
    (fun c => by
      change x (backward red _) = _
      rw [backward_scalar,map_pow,AlgHom.commutes]))

theorem backward_extension :
    ∃ E : IntermediateField F (AlgebraicClosure F), FiniteDimensional F E ∧
      IsPurelyInseparable F E ∧ (∀ z : E, z^2 ∈ Set.range (algebraMap F E)) ∧
      letI := Algebra.compHom E (algebraMap K F)
      letI := IsScalarTower.of_compHom K F E
      ∃! y, Paired red y ((IsScalarTower.toAlgHom K F E).comp x) := by
  refine ⟨backwardField red x,backward_finite red x,SquareField.purely_inseparable _,
    SquareField.exponent _,?_⟩
  let := Algebra.compHom (backwardField red x) (algebraMap K F)
  let := IsScalarTower.of_compHom K F (backwardField red x)
  exact (backward_universal red _ x).mp ⟨AlgHom.id F _⟩

end Backward

end
end PhaseTwo.PointField
