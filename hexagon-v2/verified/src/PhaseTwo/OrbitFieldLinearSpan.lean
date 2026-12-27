import PhaseTwo.OrbitFieldVertexMarks

/-! # The scheme-theoretic linear span via all linear forms -/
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

def linearSpan (I : Ideal G.Cone) : Submodule K G.lie where
  carrier := {v | ∀ p : Module.Dual K G.lie, lieRestrict I (G.model.linear p) = 0 → p v = 0}
  zero_mem' := by intro p _; exact map_zero _
  add_mem' := by
    intro v w hv hw p hp
    rw [map_add,hv p hp,hw p hp,zero_add]
  smul_mem' := by
    intro a v hv p hp
    rw [map_smul,hv p hp,smul_zero]

theorem mem_linearSpan (I : Ideal G.Cone) (v : G.lie) : v ∈ linearSpan I ↔
    ∀ a : A, lieRestrict I (G.linearJet a) = 0 → v.val.lin a = 0 := by
  refine ⟨fun h a => h (G.jetCovector a),fun h p => ?_⟩
  obtain ⟨a,rfl⟩ := G.jetCovector_surjective p
  exact h a

theorem geometric_span {H : AffineGroup K A} [IsAlgClosed K] (r : H.Reductive)
    (z : Null H) (v : H.lie) :
    v ∈ Submodule.span K (Span.closure z) ↔
      ∀ a : A, Span.lieRestrict z (H.linearJet a) = 0 → v.val.lin a = 0 := by
  rw [Span.closure_span r]
  constructor
  · intro hv a ha
    have h : Span.orbitSpan z.val ≤ LinearMap.ker (H.jetCovector a) := by
      apply Span.orbit_le.mpr
      intro u
      have e := (Span.lie_zero r z _).mp ha u
      rw [H.linearJet_apply,H.model.atVector_linear] at e
      exact e
    exact h hv
  intro h
  apply Span.orbit_test
  intro p hp
  obtain ⟨a,rfl⟩ := H.jetCovector_surjective p
  apply h
  apply (Span.lie_zero r z _).mpr
  intro u
  rw [H.linearJet_apply,H.model.atVector_linear,hp]

include c in
theorem ConeForm.span_iff (v : G.lie) :
    v ∈ linearSpan I ↔ KernelField.vector L v ∈ Submodule.span L (Span.closure x) := by
  rw [mem_linearSpan,geometric_span (red.extendField L)]
  refine scalar_annihilator (Scalar.Extends.original K L A) c.presentation.scalar_quotient
    ((lieRestrict I).toLinearMap.comp G.linearJet)
    ((Span.lieRestrict x).toLinearMap.comp (G.extendField L).linearJet) ?_
    v.val.lin (KernelField.vector L v).val.lin (KernelField.vector_eval L v)
  intro a
  change Span.lieRestrict x ((G.extendField L).linearJet (Scalar.incl K L A a)) =
    c.presentation.base (lieRestrict I (G.linearJet a))
  rw [c.base_poly,G.scalarQ_linear]

end
end PhaseTwo.OrbitField
