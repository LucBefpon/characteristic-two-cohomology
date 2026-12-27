import PhaseTwo.OrbitFieldLabelsClosed

/-! The canonical field of a geometric closure is a finite separable extension. -/
namespace PhaseTwo.OrbitFieldLabels
noncomputable section
open CharTwo IntermediateField
set_option autoImplicit false
set_option maxHeartbeats 560000
variable {K E L X Y : Type} [Field K] [Field E] [Field L] [Algebra K E] [Algebra K L]
    [Algebra E L] [IsScalarTower K E L] [LE X] [LE Y]
namespace LabelAction
variable (s : LabelAction K L X)

theorem finite_separable [Finite X] (i : X)
    (h : Module.finrank K (s.separable i) = Nat.card (s.orbit i)) :
    FiniteDimensional K (s.separable i) ∧ Algebra.IsSeparable K (s.separable i) := by
  constructor
  · apply Module.finite_of_finrank_pos
    rw [h]
    exact Nat.card_pos_iff.mpr ⟨⟨⟨i,1,s.move_one i⟩⟩,inferInstance⟩
  refine ⟨fun x => ?_⟩
  exact (isSeparable_map_iff (s.separable i).val (s.separable i).val.injective).mp
    ((s.mem_separable i x.val).mp x.property).1

/-- The finite separable field determined by a label, its degree, and its exact descent test. -/
structure FieldOfDefinition (i : X) (P : IntermediateField K L → Prop) : Prop where
  finite : FiniteDimensional K (s.separable i)
  isSeparable : Algebra.IsSeparable K (s.separable i)
  degree : Module.finrank K (s.separable i) = Nat.card (s.orbit i)
  minimal : ∀ F, P F ↔ s.separable i ≤ F
  fixed : ∀ F, P F ↔ ∀ σ ∈ F.fixingSubgroup, s.move σ i = i

theorem descends {i : X} {P : IntermediateField K L → Prop}
    (h : s.FieldOfDefinition i P) : P (s.separable i) :=
  (h.minimal _).mpr le_rfl

end LabelAction

end
end PhaseTwo.OrbitFieldLabels
