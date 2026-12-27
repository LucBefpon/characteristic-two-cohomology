import PhaseTwo.OrbitFieldLabelsClosed

/-! Geometric labels are defined over a subfield precisely when its automorphisms fix them. -/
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

theorem cone_closed_over (F : IntermediateField K L) (I : coneClosures (red.extendField L)) :
    (∃ J, coneExtend red L F J = I) ↔
      ∀ σ ∈ F.fixingSubgroup, (coneLabels red L).move σ I = I := by
  rw [← forall_restrict F (fun σ => (coneLabels red L).move σ I = I)]
  constructor
  · rintro ⟨J,rfl⟩
    exact LabelAction.fixes_image _ _ _ (coneExtend_move red L F) J
  intro h
  apply (cone_closed_iff red L F I).mpr
  intro x hx
  obtain ⟨y,rfl⟩ := LabelAction.separable_le _ _ h x hx
  exact y.property

def coneClosed : coneClosures red ≃o (coneLabels red L).fixed :=
  isoOfRange (coneBase red L) _ (cone_closed_fixed red L)

theorem coneClosed_apply (I : coneClosures red) : (coneClosed red L I).val = coneBase red L I := rfl

def coneSubfield (F : IntermediateField K L) : coneClosures (red.extendField F) ≃o
    {I : coneClosures (red.extendField L) | ∀ σ ∈ F.fixingSubgroup, (coneLabels red L).move σ I = I} :=
  isoOfRange (coneExtend red L F) _ (cone_closed_over red L F)

theorem coneSubfield_apply (F : IntermediateField K L) (I : coneClosures (red.extendField F)) :
    (coneSubfield red L F I).val = coneExtend red L F I := rfl

theorem group_closed_over (F : IntermediateField K L) (I : involutionClosures (red.extendField L)) :
    (∃ J, groupExtend red L F J = I) ↔
      ∀ σ ∈ F.fixingSubgroup, (groupLabels red L).move σ I = I := by
  rw [← forall_restrict F (fun σ => (groupLabels red L).move σ I = I)]
  constructor
  · rintro ⟨J,rfl⟩
    exact LabelAction.fixes_image _ _ _ (groupExtend_move red L F) J
  intro h
  apply (group_closed_iff red L F I).mpr
  intro x hx
  obtain ⟨y,rfl⟩ := LabelAction.separable_le _ _ h x hx
  exact y.property

def groupClosed : involutionClosures red ≃o (groupLabels red L).fixed :=
  isoOfRange (groupBase red L) _ (group_closed_fixed red L)

theorem groupClosed_apply (I : involutionClosures red) : (groupClosed red L I).val = groupBase red L I := rfl

def groupSubfield (F : IntermediateField K L) : involutionClosures (red.extendField F) ≃o
    {I : involutionClosures (red.extendField L) | ∀ σ ∈ F.fixingSubgroup, (groupLabels red L).move σ I = I} :=
  isoOfRange (groupExtend red L F) _ (group_closed_over red L F)

theorem groupSubfield_apply (F : IntermediateField K L) (I : involutionClosures (red.extendField F)) :
    (groupSubfield red L F I).val = groupExtend red L F I := rfl

theorem order_closed (J : involutionClosures red) :
    order (red.extendField L) (groupClosed red L J).val =
      (coneClosed red L (order red J)).val := order_base red L J

theorem order_subfield (F : IntermediateField K L) (J : involutionClosures (red.extendField F)) :
    order (red.extendField L) (groupSubfield red L F J).val =
      (coneSubfield red L F (order (red.extendField F) J)).val := order_extend red L F J

omit [IsAlgClosed L] in
theorem order_separable (J : involutionClosures (red.extendField L)) :
    (coneLabels red L).separable (order (red.extendField L) J) =
    (groupLabels red L).separable J := by
  rw [LabelAction.separable,LabelAction.separable,order_field]

end
end PhaseTwo.OrbitFieldLabels
