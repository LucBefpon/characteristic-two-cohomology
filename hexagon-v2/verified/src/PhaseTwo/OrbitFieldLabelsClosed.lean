import PhaseTwo.OrbitFieldLabelsImage
import PhaseTwo.OrbitFieldLabelsSplitting
import PhaseTwo.OrbitFieldLabelsFixed

/-! Exact descent over any intermediate field of any algebraically closed comparison field. -/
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
variable (L : Type) [Field L] [Algebra K L] [CharP L 2]
variable [IsAlgClosed L]

theorem cone_closed_iff (F : IntermediateField K L) (I : coneClosures (red.extendField L)) :
    (∃ J, coneExtend red L F J = I) ↔ (coneLabels red L).separable I ≤ F := by
  constructor
  · rintro ⟨J,rfl⟩
    exact cone_subfield red L F J
  obtain ⟨E,hf,hg,a,t,hc,_⟩ := splitting red L
  obtain ⟨i,rfl⟩ := hc I
  exact cone_image_ascent red L E i F

theorem cone_closed_degree (I : coneClosures (red.extendField L)) :
    Module.finrank K ((coneLabels red L).separable I) = Nat.card ((coneLabels red L).orbit I) := by
  obtain ⟨E,hf,hg,a,t,hc,_⟩ := splitting red L
  obtain ⟨i,rfl⟩ := hc I
  exact LabelAction.image_degree _ _ _ (coneExtend_move red L E) i

theorem cone_closed_fixed (I : coneClosures (red.extendField L)) :
    (∃ J, coneBase red L J = I) ↔ I ∈ (coneLabels red L).fixed := by
  constructor
  · rintro ⟨J,rfl⟩ σ
    exact cone_move_base red L σ J
  obtain ⟨E,hf,hg,a,t,hc,_⟩ := splitting red L
  obtain ⟨i,rfl⟩ := hc I
  intro h
  have hm := (LabelAction.fixed_image_iff _ _ _ (coneExtend_move red L E) i).mp h
  obtain ⟨j,rfl⟩ := (cone_base_range red E i).mpr hm
  exact ⟨j,(coneExtend_base red L E j).symm⟩

theorem group_closed_iff (F : IntermediateField K L) (I : involutionClosures (red.extendField L)) :
    (∃ J, groupExtend red L F J = I) ↔ (groupLabels red L).separable I ≤ F := by
  constructor
  · rintro ⟨J,rfl⟩
    exact group_subfield red L F J
  obtain ⟨E,hf,hg,a,t,_,hj⟩ := splitting red L
  obtain ⟨i,rfl⟩ := hj I
  exact group_image_ascent red L E i F

theorem group_closed_degree (I : involutionClosures (red.extendField L)) :
    Module.finrank K ((groupLabels red L).separable I) = Nat.card ((groupLabels red L).orbit I) := by
  obtain ⟨E,hf,hg,a,t,_,hj⟩ := splitting red L
  obtain ⟨i,rfl⟩ := hj I
  exact LabelAction.image_degree _ _ _ (groupExtend_move red L E) i

theorem group_closed_fixed (I : involutionClosures (red.extendField L)) :
    (∃ J, groupBase red L J = I) ↔ I ∈ (groupLabels red L).fixed := by
  constructor
  · rintro ⟨J,rfl⟩ σ
    exact group_move_base red L σ J
  obtain ⟨E,hf,hg,a,t,_,hj⟩ := splitting red L
  obtain ⟨i,rfl⟩ := hj I
  intro h
  have hm := (LabelAction.fixed_image_iff _ _ _ (groupExtend_move red L E) i).mp h
  obtain ⟨j,rfl⟩ := (group_base_range red E i).mpr hm
  exact ⟨j,(groupExtend_base red L E j).symm⟩

end
end PhaseTwo.OrbitFieldLabels
