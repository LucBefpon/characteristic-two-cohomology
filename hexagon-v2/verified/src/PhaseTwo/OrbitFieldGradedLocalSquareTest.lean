import PhaseTwo.OrbitFieldGradedLocalSquareIso

/-! # Purely inseparable descent is equivalent to descent of the relative square map -/

namespace PhaseTwo.OrbitFieldGradedLocal
noncomputable section
open CharTwo CharTwo.Symbol Multiplicity
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 780000

variable {K L A B : Type} [Field K] [Field L] [Algebra K L]
    [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    {m : Ideal A} {n : Ideal B}

variable [CharP K 2] {q : A →ₐ[K] K}
    {v : AlgebraicClosure K ⊗[K] Tangent (RingHom.ker q) →ₐ[AlgebraicClosure K]
      AlgebraicClosure K ⊗[K] Tangent n}

theorem Comparison.relative_iff (hv : Comparison v)
    (hs : GeometricSquares K (Tangent (RingHom.ker q))) :
    SquareModel v ↔ SquareFirst v := by
  refine ⟨SquareModel.first,fun h => hv.square_descend hs ?_⟩
  obtain ⟨u,_,hu⟩ := hv.square_iff.mp h
  intro x
  exact ground_sq_of_defined roots_square ⟨u ((1:roots K) ⊗ₜ[K] x),by rw [← hu,up_one]⟩

theorem Comparison.relative_pure [Algebra.FiniteType K A]
    (hv : Comparison v) (hs : GeometricSquares K (Tangent (RingHom.ker q))) :
    SquareModel v ↔ ∃ E : IntermediateField K (AlgebraicClosure K), FiniteDimensional K E ∧
      IsPurelyInseparable K E ∧ (∀ z : E, ∃ c : K, z^2 = algebraMap K E c) ∧ Realizes E v :=
  (hv.relative_iff hs).trans hv.pure_iff

theorem Comparison.ground_tests [Algebra.FiniteType K A]
    (hv : Comparison v) (hs : GeometricSquares K (Tangent (RingHom.ker q))) :
    GroundFirst v ↔ SquareModel v ∧
      ∃ E : IntermediateField K (AlgebraicClosure K), FiniteDimensional K E ∧
        IsGalois K E ∧ Realizes E v := by
  rw [hv.relative_iff hs,hv.ground_iff]

end
end PhaseTwo.OrbitFieldGradedLocal
