import PhaseTwo.OrbitFieldGradedLocalTransport
import PhaseTwo.OrbitFieldLengthMarks
import PhaseTwo.CGraded
import PhaseTwo.OrbitFieldChange

/-! # Paired rational marks yield a homogeneous reduction over every geometric field -/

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

theorem geometric :
    ∃ u : L ⊗[K] Tangent (RingHom.ker q) →ₐ[L] L ⊗[K] Tangent (RingHom.ker p), Comparison u := by
  obtain ⟨_,hc,hl⟩ := OrbitFieldLength.marks f h
  obtain ⟨_,v,hv,_,hb,_⟩ := theoremC_graded hc hl
  exact ⟨_,comparison f.group.presentation.scalar_quotient q
    f.cone.presentation.scalar_quotient p v hv hb⟩

theorem over_closed (E : Type) [Field E] [Algebra K E] [IsAlgClosed E] :
    ∃ u : E ⊗[K] Tangent (RingHom.ker q) →ₐ[E] E ⊗[K] Tangent (RingHom.ker p), Comparison u := by
  let := charP_of_injective_algebraMap (algebraMap K E).injective 2
  obtain ⟨_,g⟩ := f.change E
  exact geometric g h

theorem geometric_iso :
    IsReduced (L ⊗[K] Tangent (RingHom.ker p)) ∧
    ∃ e : Reduced (L ⊗[K] Tangent (RingHom.ker q)) ≃ₐ[L] L ⊗[K] Tangent (RingHom.ker p),
      ∀ r : ℕ, e '' (Ideal.Quotient.mk (nilradical (L ⊗[K] Tangent (RingHom.ker q))) ''
        (part K L (RingHom.ker q) r : Set _)) = (part K L (RingHom.ker p) r : Set _) := by
  obtain ⟨u,hu⟩ := geometric f h
  exact ⟨hu.reduced,hu.iso,hu.homogeneous⟩

end
end PhaseTwo.OrbitFieldGradedLocal
