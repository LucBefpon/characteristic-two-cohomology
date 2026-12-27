import PhaseTwo.OrbitFieldTangent
import PhaseTwo.OrbitFieldLengthJets
import PhaseTwo.Multiplicity

/-! # Scalar extension of the entire scheme linear span -/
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
open OrbitFieldLength

theorem ConeForm.lift_origin :
    lift c.presentation.scalar_quotient c.origin = Span.lieOrigin (red.extendField L) x := by
  apply FieldTest.point_injective c.presentation.scalar_quotient
  exact AlgHom.ext fun b => (lift_apply _ _ b).trans (c.origin_base b).symm

theorem GroupForm.lift_identity :
    lift g.presentation.scalar_quotient g.identity = Span.groupOne (red.extendField L) x := by
  apply FieldTest.point_injective g.presentation.scalar_quotient
  exact AlgHom.ext fun b => (lift_apply _ _ b).trans (g.identity_base b).symm

include c in
theorem ConeForm.span_finrank :
    Module.finrank K (linearSpan I) = Module.finrank L (Submodule.span L (Span.closure x)) := by
  let : Algebra.FiniteType K G.Cone := Algebra.FiniteType.of_surjective _ G.polyD.restrict_surjective
  let := Multiplicity.lie_finite (red.extendField L) x
  have h := tangent_base c.presentation.scalar_quotient c.origin
  rw [c.lift_origin] at h
  rw [← lie_image c,← Span.lie_image (red.extendField L)]
  exact (LinearEquiv.ofInjective _ (lieDifferential_inj c)).finrank_eq.symm.trans
    (h.trans (LinearEquiv.ofInjective _
      (Span.lieDifferential_inj (red.extendField L) x)).finrank_eq)

include c in
theorem ConeForm.span_base :
    ((linearSpan I).baseChange L).map (KernelField.lieEquiv G L).toLinearMap =
      Submodule.span L (Span.closure x) := by
  let := (G.extendField L).finite_lie
  apply Submodule.eq_of_le_of_finrank_le
  · rw [Submodule.baseChange_eq_span,Submodule.map_span,Submodule.map_coe,Set.image_image]
    apply Submodule.span_le.mpr
    rintro _ ⟨v,hv,rfl⟩
    exact (c.span_iff v).mp hv
  rw [← c.span_finrank]
  exact (ABDimension.finrank_scalar
    (ABDimension.restrict_base (KernelField.lieEquiv G L) (linearSpan I) _ rfl)).le

def ConeForm.span_equiv :
    L ⊗[K] (linearSpan I) ≃ₗ[L] Submodule.span L (Span.closure x) :=
  ABDimension.restrict_base (KernelField.lieEquiv G L) _ _ c.span_base

theorem ConeForm.span_equiv_tmul (t : L) (v : linearSpan I) :
    (c.span_equiv (t ⊗ₜ[K] v)).val = t • KernelField.vector L v :=
  KernelField.lieEquiv_tmul L t v.val

end
end PhaseTwo.OrbitField
