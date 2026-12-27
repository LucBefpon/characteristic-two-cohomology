import PhaseTwo.OrbitFieldVertexPair
import PhaseTwo.ConeLinear

/-! # Theorem C at the vertices of any ground-field pair -/
namespace PhaseTwo.OrbitField
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.AlgebraAction
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 840000
open CharTwo.AstraSprint.Orbit CharTwo.AstraSprint.Lines CharTwo.Extension.Integration
open CharTwo.Extension.TangentAndRees CharTwo.Extension.OrbitGeometry
open Orbit SquarePair
variable {K A L : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] {G : AffineGroup K A} [Field L] [Algebra K L]
    [CharP L 2] [IsAlgClosed L] {red : G.Reductive} {x : Null (G.extendField L)}
    {I : Ideal G.Cone} {J : Ideal G.Involutions}
open CharTwo.Symbol CharTwo.ExtensionA204.FaceAndDoubleRees
open Presentation
variable (c : ConeForm red I x) (g : GroupForm red J x) (f : Forms red I J x)
open CharTwo.AffineGroup.OrbitRank
open Multiplicity

structure Vertex (f : Forms red I J x) : Prop where
  pair : Paired red (f.cone.origin.comp (Presentation.restriction K I))
    (f.group.identity.comp (Presentation.restriction K J))
  injective_lie : Function.Injective (lieDifferential f.cone)
  injective_group : Function.Injective (groupDifferential f.group)
  lie : LinearMap.range (lieDifferential f.cone) = linearSpan I
  group : LinearMap.range (groupDifferential f.group) = linearSpan I
  span : ((linearSpan I).baseChange L).map (KernelField.lieEquiv G L).toLinearMap =
    Submodule.span L (Span.closure x)
  ideals : (RingHom.ker (initialMap G J).toRingHom).radical = I.comap G.polyD.restrict.toRingHom
  local_eq : EqualAt f.group.identity f.cone.origin
  graded :
    let m := RingHom.ker f.group.identity
    let n := RingHom.ker f.cone.origin
    IsReduced (Tangent n) ∧
    ∃ (u : Tangent m →ₐ[K] Tangent n) (h : Cone.Comparison u),
      (∀ a, u a = 0 ↔ a^2 = 0) ∧ Function.Bijective (h.onPiece 1) ∧
      (∀ q, h.iso '' (Ideal.Quotient.mk (nilradical (Tangent m)) ''
        (piece K m q : Set (Tangent m))) = (piece K n q : Set (Tangent n))) ∧
      ∀ q : ℕ, Module.length (G.Cone ⧸ I) ((G.Cone ⧸ I) ⧸ n^q) ≤
        Module.length (G.Involutions ⧸ J) ((G.Involutions ⧸ J) ⧸ m^q)

theorem Forms.vertex : Vertex f := by
  let : Algebra.FiniteType K G.Cone := Algebra.FiniteType.of_surjective _ G.polyD.restrict_surjective
  let : Algebra.FiniteType K G.Involutions :=
    Algebra.FiniteType.of_surjective _ (Inversion.restrict_surjective G.σ)
  obtain ⟨u,h⟩ := f.compares
  exact ⟨f.vertex_pair,lieDifferential_inj f.cone,groupDifferential_inj f.group,lie_image f.cone,
    group_image f,f.cone.span_base,f.initial_radical,f.vertex_equal,
    h.reduced,u,h,h.zero,h.linear f.vertex_equal,h.homogeneous,h.length_le⟩

theorem theoremC_vertex_field (red : G.Reductive) (J : involutionClosures red) :
    ∃ (z : Null (G.extendField (AlgebraicClosure K)))
      (k : Forms red (order red J).val J.val z), Vertex k := by
  obtain ⟨z,hz⟩ := J.property
  exact ⟨z,hz.pair,hz.pair.vertex⟩

end
end PhaseTwo.OrbitField
