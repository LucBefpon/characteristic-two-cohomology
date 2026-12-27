import PhaseTwo.OrbitFieldGradedLocalSquareCriterion

/-! # Square-subalgebra tests on the two tangent cones at paired marks -/

namespace PhaseTwo.OrbitFieldGradedLocal
noncomputable section
open CharTwo CharTwo.Symbol Multiplicity
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 780000
open CharTwo.AffineGroup CharTwo.AffineGroup.AlgebraAction
open CharTwo.AstraSprint.Orbit CharTwo.AstraSprint.Lines CharTwo.Extension.Integration
open CharTwo.Extension.TangentAndRees CharTwo.Extension.OrbitGeometry
open Orbit SquarePair LineField OrbitField _root_.PhaseTwo.Span
variable {K A L : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] {G : AffineGroup K A} [Field L] [Algebra K L]
    [CharP L 2] [IsAlgClosed L] {red : G.Reductive} {x : Null (G.extendField L)}
    {I : Ideal G.Cone} {J : Ideal G.Involutions}
    (f : Forms red I J x) {p : (G.Cone ⧸ I) →ₐ[K] K} {q : (G.Involutions ⧸ J) →ₐ[K] K}
    (h : Paired red (p.comp (Ideal.Quotient.mkₐ K I)) (q.comp (Ideal.Quotient.mkₐ K J)))
include f h


theorem geometric_square_domain :
    GeometricDomain K (squares K (Tangent (RingHom.ker q))) :=
  squares_geometric (geometric_squares f h) fun M _ _ => (profile_scalar f h M).irreducible

theorem pure_iff :
    PureComparison K (RingHom.ker q) (RingHom.ker p) ↔
      SquarePresentation K (RingHom.ker q) (RingHom.ker p) := by
  let : Algebra.FiniteType K G.Involutions :=
    Algebra.FiniteType.of_surjective _ (Inversion.restrict_surjective G.σ)
  exact pure_criterion (profile_scalar f h (AlgebraicClosure K)) (geometric_squares f h)

theorem ground_iff :
    Cone.Compares K (RingHom.ker q) (RingHom.ker p) ↔
      ∃ e : squares K (Tangent (RingHom.ker q)) ≃ₐ[K] squares K (Tangent (RingHom.ker p)),
        SquareGraded e ∧ SquareLinear e :=
  ground_criterion (profile_scalar f h (AlgebraicClosure K)) (geometric_squares f h)

theorem square_algebras (E : Type) [Field E] [Algebra K E] [IsAlgClosed E] :
    Nonempty (E ⊗[K] squares K (Tangent (RingHom.ker q)) ≃ₐ[E]
      E ⊗[K] squares K (Tangent (RingHom.ker p))) := by
  obtain ⟨v,hv⟩ := over_closed f h E
  exact ⟨square_extends.equiv.trans
    ((hv.squareIso (geometric_squares f h)).trans square_extends.equiv.symm)⟩

theorem finite_square_algebras :
    ∃ E : IntermediateField K (AlgebraicClosure K), FiniteDimensional K E ∧
      Nonempty (E ⊗[K] squares K (Tangent (RingHom.ker q)) ≃ₐ[E]
        E ⊗[K] squares K (Tangent (RingHom.ker p))) := by
  obtain ⟨E,he,v,hv⟩ := finite_comparison f h
  exact ⟨E,he,⟨square_extends.equiv.trans
    ((hv.squareIso (geometric_squares f h)).trans square_extends.equiv.symm)⟩⟩

end
end PhaseTwo.OrbitFieldGradedLocal
