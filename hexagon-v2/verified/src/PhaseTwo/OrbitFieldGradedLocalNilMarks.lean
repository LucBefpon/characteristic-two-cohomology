import PhaseTwo.OrbitFieldGradedLocalReducedIso

/-! # Reduction of the tangent cone at paired rational marks -/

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


theorem geometric_squares : GeometricSquares K (Tangent (RingHom.ker q)) :=
  fun R _ _ x => ((profile_scalar f h R).nil x).mp

/-- There is a single finite purely inseparable extension of exponent at
most one over which the reduction is geometrically integral. -/
theorem finite_reduction :
    ∃ E : IntermediateField K (roots K), FiniteDimensional K E ∧ IsPurelyInseparable K E ∧
      (∀ z : E, ∃ c : K, z^2 = algebraMap K E c) ∧
      NilStable K E (Tangent (RingHom.ker q)) ∧
      ReducedDomain K E (Tangent (RingHom.ker q)) := by
  let : Algebra.FiniteType K G.Involutions :=
    Algebra.FiniteType.of_surjective _ (Inversion.restrict_surjective G.σ)
  let := tangent_finite K (RingHom.ker q)
  obtain ⟨E,hf,hi,hd,hs⟩ := nil_stable (geometric_squares f h)
  exact ⟨E,hf,hi,hd,hs,hs.geometric (fun M _ _ => (profile_scalar f h M).irreducible)⟩

variable {E : Type} [Field E] [Algebra K E]
    {u : E ⊗[K] Tangent (RingHom.ker q) →ₐ[E] E ⊗[K] Tangent (RingHom.ker p)}

theorem stable_of_comparison (hu : Comparison u) : NilStable K E (Tangent (RingHom.ker q)) := by
  apply hu.nil_stable
  intro M _ _
  have := (profile_scalar f h M).domain
  infer_instance

/-- A separably defined comparison forces the original reduced cone
to be geometrically integral. -/
theorem domain_of_separable [Algebra.IsSeparable K E] (hu : Comparison u)
    (R : Type) [Field R] [Algebra K R] :
    IsDomain (R ⊗[K] Reduced (Tangent (RingHom.ker q))) := by
  have hs := stable_of_comparison f h hu
  have he := nil_separable (Scalar.Extends.original K E (Tangent (RingHom.ker q)))
  let e := reducedChange (Scalar.Extends.original K R _) (nil_arbitrary hs he)
  have := (profile_scalar f h R).irreducible
  have : IsDomain (Reduced (R ⊗[K] Tangent (RingHom.ker q))) := Ideal.Quotient.isDomain _
  exact e.injective.isDomain e

theorem domain_perfect [PerfectField K] (R : Type) [Field R] [Algebra K R] :
    IsDomain (R ⊗[K] Reduced (Tangent (RingHom.ker q))) := by
  obtain ⟨E,_,hg,u,hu⟩ := galois_comparison f h
  exact domain_of_separable f h hu R

theorem finite_reduced_comparison :
    ∃ D : IntermediateField K (AlgebraicClosure K), FiniteDimensional K D ∧
      FreshIso K D (RingHom.ker q) (RingHom.ker p) := by
  obtain ⟨D,hf,u,hu⟩ := finite_comparison f h
  exact ⟨D,hf,hu.fresh⟩

theorem galois_reduced_comparison [PerfectField K] :
    ∃ D : IntermediateField K (AlgebraicClosure K), FiniteDimensional K D ∧ IsGalois K D ∧
      ScalarIso K D (RingHom.ker q) (RingHom.ker p) := by
  obtain ⟨D,hf,hg,u,hu⟩ := galois_comparison f h
  exact ⟨D,hf,hg,hu.scalar⟩

end
end PhaseTwo.OrbitFieldGradedLocal
