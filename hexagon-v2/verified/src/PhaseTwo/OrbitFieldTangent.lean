import PhaseTwo.OrbitFieldDifferential

/-! # The two tangent spaces and the scheme linear span over any field -/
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

theorem geometric_group_tangent {H : AffineGroup K A} [IsAlgClosed K] (r : H.Reductive)
    (z : Null H) (v : H.lie) :
    v ∈ Submodule.span K (Span.closure z) ↔
      ∀ a : A, Span.groupRestrict r z a = 0 → v.val.lin a = 0 := by
  rw [← (Span.vertex r z).group_range,Span.group_image]
  constructor
  · intro hv a ha
    apply hv
    rintro _ ⟨g,rfl⟩
    exact (Span.group_zero r z a).mp ha g
  intro h a ha
  exact h a ((Span.group_zero r z a).mpr (fun g => ha _ ⟨g,rfl⟩))

include f in
theorem Forms.group_span (v : G.lie) :
    v ∈ linearSpan I ↔ ∀ a : A, groupRestrict J a = 0 → v.val.lin a = 0 := by
  rw [f.cone.span_iff,geometric_group_tangent (red.extendField L)]
  exact (scalar_annihilator (Scalar.Extends.original K L A) f.group.presentation.scalar_quotient
    (groupRestrict J).toLinearMap (Span.groupRestrict (red.extendField L) x).toLinearMap
    (fun a => (f.group.base_coord a).symm) v.val.lin (KernelField.vector L v).val.lin
    (KernelField.vector_eval L v)).symm

theorem group_image : LinearMap.range (groupDifferential f.group) = linearSpan I := by
  ext v
  rw [f.group_span]
  constructor
  · rintro ⟨w,rfl⟩ a ha
    change w.val (groupRestrict J a) = 0
    rw [ha,map_zero]
  intro hv
  have h : LinearMap.ker (groupRestrict J).toLinearMap ≤ LinearMap.ker v.val.lin := fun a => hv a
  let w := LinearMap.liftOfSurjective (f := (groupRestrict J).toLinearMap)
    (group_onto J) ⟨v.val.lin,h⟩
  have hw : ∀ a, w (groupRestrict J a) = v.val.lin a :=
    fun _ => LinearMap.equivOfSurjective_apply _ h
  have hmem : w ∈ tangentSpace f.group.identity := by
    intro b c
    obtain ⟨a,rfl⟩ := group_onto J b
    obtain ⟨d,rfl⟩ := group_onto J c
    rw [← map_mul,hw,hw,hw,GroupForm.identity_apply,GroupForm.identity_apply,v.property]
  exact ⟨⟨w,hmem⟩,Subtype.ext (Dual.ext hw)⟩

def Forms.differential :
    tangentSpace f.group.identity ≃ₗ[K] tangentSpace f.cone.origin :=
  ((LinearEquiv.ofInjective _ (groupDifferential_inj f.group)).trans
    (LinearEquiv.ofEq _ _ ((group_image f).trans (lie_image f.cone).symm))).trans
      (LinearEquiv.ofInjective _ (lieDifferential_inj f.cone)).symm

theorem Forms.differential_apply (v : tangentSpace f.group.identity) :
    lieDifferential f.cone (f.differential v) = groupDifferential f.group v := by
  let e := LinearEquiv.ofInjective _ (lieDifferential_inj f.cone)
  let z : LinearMap.range (lieDifferential f.cone) :=
    ⟨groupDifferential f.group v,by rw [lie_image,← group_image f]; exact ⟨v,rfl⟩⟩
  exact congrArg Subtype.val (e.apply_symm_apply z)

end
end PhaseTwo.OrbitField
