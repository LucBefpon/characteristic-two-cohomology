import PhaseTwo.OrbitFieldGradedLocalGeometric
import PhaseTwo.OrbitFieldGradedLocalDomain
import PhaseTwo.OrbitFieldGradedLocalProfile
import PhaseTwo.OrbitFieldGradedLocalFinite

/-! # Universal irreducibility, square-zero tests and finite comparisons at paired marks -/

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

theorem geometric_profile :
    Profile (L ⊗[K] Tangent (RingHom.ker q)) (L ⊗[K] Tangent (RingHom.ker p))
      (part K L (RingHom.ker q) 1) := by
  obtain ⟨_,hc,hl⟩ := OrbitFieldLength.marks f h
  have := domain_at hc hl
  let e := gradedEquiv f.cone.presentation.scalar_quotient p
  have := e.injective.isDomain e
  obtain ⟨v,hv⟩ := geometric f h
  exact hv.profile

theorem profile :
    Profile (Tangent (RingHom.ker q)) (Tangent (RingHom.ker p)) (piece K (RingHom.ker q) 1) :=
  profile_ground (geometric_profile f h)

theorem profile_scalar (E : Type) [Field E] [Algebra K E] :
    Profile (E ⊗[K] Tangent (RingHom.ker q)) (E ⊗[K] Tangent (RingHom.ker p))
      (part K E (RingHom.ker q) 1) := by
  let M := AlgebraicClosure E
  let := Algebra.compHom M (algebraMap K E)
  let := IsScalarTower.of_compHom K E M
  let := charP_of_injective_algebraMap (algebraMap K M).injective 2
  obtain ⟨_,g⟩ := f.change M
  exact profile_down (geometric_profile g h)

theorem finite_comparison :
    ∃ D : IntermediateField K (AlgebraicClosure K), FiniteDimensional K D ∧
      ∃ u : D ⊗[K] Tangent (RingHom.ker q) →ₐ[D] D ⊗[K] Tangent (RingHom.ker p), Comparison u := by
  let : Algebra.FiniteType K G.Involutions :=
    Algebra.FiniteType.of_surjective _ (Inversion.restrict_surjective G.σ)
  obtain ⟨_,hv⟩ := over_closed f h (AlgebraicClosure K)
  obtain ⟨D,hd,u,hu,_⟩ := hv.finite
  exact ⟨D,hd,u,hu⟩

theorem galois_comparison [PerfectField K] :
    ∃ D : IntermediateField K (AlgebraicClosure K), FiniteDimensional K D ∧ IsGalois K D ∧
      ∃ u : D ⊗[K] Tangent (RingHom.ker q) →ₐ[D] D ⊗[K] Tangent (RingHom.ker p), Comparison u := by
  let : Algebra.FiniteType K G.Involutions :=
    Algebra.FiniteType.of_surjective _ (Inversion.restrict_surjective G.σ)
  obtain ⟨_,hv⟩ := over_closed f h (AlgebraicClosure K)
  obtain ⟨D,hd,hg,u,hu,_⟩ := hv.galois
  exact ⟨D,hd,hg,u,hu⟩

variable {D R : Type} [Field D] [Field R] [Algebra K D] [Algebra K R] [Algebra D R]
    [IsScalarTower K D R]

theorem extend_comparison
    {u : D ⊗[K] Tangent (RingHom.ker q) →ₐ[D] D ⊗[K] Tangent (RingHom.ker p)}
    (hu : Comparison u) : Comparison (extend R u) := by
  let := charP_of_injective_algebraMap (algebraMap K R).injective 2
  have := (profile_scalar f h R).domain
  exact hu.ascend (extend_up u) inferInstance

end
end PhaseTwo.OrbitFieldGradedLocal
