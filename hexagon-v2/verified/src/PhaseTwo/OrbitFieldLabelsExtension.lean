import PhaseTwo.OrbitFieldLabelsReflection
import PhaseTwo.OrbitFieldLabelsPaired

/-! Order embeddings between label sets of two fields in a common tower. -/
namespace PhaseTwo.OrbitFieldLabels
noncomputable section
open CharTwo CharTwo.Lattice CharTwo.AffineGroup
open CharTwo.AstraSprint CharTwo.AstraSprint.Lines CharTwo.Extension.Integration
open HeightConjugate KernelField LineField OrbitField OrbitFieldStabilizer OrbitFieldMarkedPair
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 900000
open OrbitFieldSplit
variable {K A : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] {G : AffineGroup K A}
    (red : G.Reductive)
variable (E : Type) [Field E] [Algebra K E] [CharP E 2]
variable (F : Type) [Field F] [Algebra K F] [CharP F 2] [Algebra F E] [IsScalarTower K F E]

def coneExtend : coneClosures (red.extendField F) ↪o coneClosures (red.extendField E) where
  toFun i := ⟨i.val.map (coneTransition red E F),(coneTransition_mem red E F _).mpr i.property⟩
  inj' := fun _ _ h => Subtype.ext (ideal_injective (coneTransition_extends red E F)
    (congrArg Subtype.val h))
  map_rel_iff' := fun {i j} => ideal_order E (coneTransition_extends red E F) i.val j.val

theorem coneExtend_apply (I : coneClosures (red.extendField F)) :
    (coneExtend red E F I).val = I.val.map (coneTransition red E F) := rfl

theorem coneExtend_base (I : coneClosures red) :
    coneExtend red E F (coneBase red F I) = coneBase red E I :=
  Subtype.ext (transition_map (coneModel red E) (coneModel red F) (coneModel (red.extendField F) E) I.val)

theorem coneExtend_move {σ : E ≃ₐ[K] E} {τ : F ≃ₐ[K] F}
    (h : ∀ x, σ (algebraMap F E x) = algebraMap F E (τ x)) (I : coneClosures (red.extendField F)) :
    (coneLabels red E).move σ (coneExtend red E F I) =
      coneExtend red E F ((coneLabels red F).move τ I) :=
  Subtype.ext (translate_transition (coneModel red E) (coneModel red F) (coneModel (red.extendField F) E)
    τ σ h I.val)

theorem coneExtend_comp (L : Type) [Field L] [Algebra K L] [Algebra E L] [IsScalarTower K E L]
    [Algebra F L] [IsScalarTower K F L] [IsScalarTower F E L] [CharP L 2]
    (I : coneClosures (red.extendField F)) : coneExtend red L E (coneExtend red E F I) = coneExtend red L F I := by
  apply Subtype.ext
  rw [coneExtend_apply,coneExtend_apply,Ideal.map_map,coneTransition_comp,coneExtend_apply]

def groupExtend : involutionClosures (red.extendField F) ↪o involutionClosures (red.extendField E) where
  toFun i := ⟨i.val.map (groupTransition red E F),(groupTransition_mem red E F _).mpr i.property⟩
  inj' := fun _ _ h => Subtype.ext (ideal_injective (groupTransition_extends red E F)
    (congrArg Subtype.val h))
  map_rel_iff' := fun {i j} => ideal_order E (groupTransition_extends red E F) i.val j.val

theorem groupExtend_apply (I : involutionClosures (red.extendField F)) :
    (groupExtend red E F I).val = I.val.map (groupTransition red E F) := rfl

theorem groupExtend_base (I : involutionClosures red) :
    groupExtend red E F (groupBase red F I) = groupBase red E I :=
  Subtype.ext (transition_map (groupModel red E) (groupModel red F) (groupModel (red.extendField F) E) I.val)

theorem groupExtend_move {σ : E ≃ₐ[K] E} {τ : F ≃ₐ[K] F}
    (h : ∀ x, σ (algebraMap F E x) = algebraMap F E (τ x)) (I : involutionClosures (red.extendField F)) :
    (groupLabels red E).move σ (groupExtend red E F I) =
      groupExtend red E F ((groupLabels red F).move τ I) :=
  Subtype.ext (translate_transition (groupModel red E) (groupModel red F) (groupModel (red.extendField F) E)
    τ σ h I.val)

theorem groupExtend_comp (L : Type) [Field L] [Algebra K L] [Algebra E L] [IsScalarTower K E L]
    [Algebra F L] [IsScalarTower K F L] [IsScalarTower F E L] [CharP L 2]
    (I : involutionClosures (red.extendField F)) : groupExtend red L E (groupExtend red E F I) = groupExtend red L F I := by
  apply Subtype.ext
  rw [groupExtend_apply,groupExtend_apply,Ideal.map_map,groupTransition_comp,groupExtend_apply]

end
end PhaseTwo.OrbitFieldLabels
