import PhaseTwo.PointFieldAction
import PhaseTwo.LineFieldLevi

/-! # Transport of obstruction fields by central isogenies and equality for Levi inclusions -/
namespace PhaseTwo.PointField
noncomputable section
open CharTwo CharTwo.AffineGroup SquarePair
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 800000
variable {K A : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] {G : AffineGroup K A}
variable {B : Type} [CommRing B] [Algebra K B] [Algebra.FiniteType K B]
    {H : AffineGroup K B} (f : H.Hom G)
variable {F : Type} [Field F] [Algebra K F] [CharP F 2]
variable (redG : G.Reductive) (redH : H.Reductive)

section Forward
variable (x : H.Cone →ₐ[K] F)

theorem forward_push (h : Matches redG redH f) :
    forwardField redG (x.comp f.pullN) ≤ forwardField redH x := by
  apply (forward_minimal redG _ _).mpr
  intro b
  rw [AlgHom.comp_apply,h.forward_natural]
  exact (forward_minimal redH x _).mp le_rfl _

theorem forward_levi (h : CharTwo.AstraSprint.Levi.IsLevi (f.scalarExtension (AlgebraicClosure K))) :
    forwardField redG (x.comp f.pullN) = forwardField redH x := by
  have h' := matches_levi redG redH f h
  apply le_antisymm (forward_push _ _ _ _ h')
  apply (forward_minimal redH x _).mpr
  intro b
  obtain ⟨c,rfl⟩ := LineField.closed_group f (UpperField.closed_descent h.1) b
  rw [← h'.forward_natural,← AlgHom.comp_apply x]
  exact (forward_minimal redG _ _).mp le_rfl _
end Forward

section Backward
variable (x : H.Involutions →ₐ[K] F)

theorem backward_push (h : Matches redG redH f) :
    backwardField redG (x.comp f.pullI) ≤ backwardField redH x := by
  apply (backward_minimal redG _ _).mpr
  intro b
  rw [AlgHom.comp_apply,h.backward_natural]
  exact (backward_minimal redH x _).mp le_rfl _

theorem backward_levi (h : CharTwo.AstraSprint.Levi.IsLevi (f.scalarExtension (AlgebraicClosure K))) :
    backwardField redG (x.comp f.pullI) = backwardField redH x := by
  have h' := matches_levi redG redH f h
  apply le_antisymm (backward_push _ _ _ _ h')
  apply (backward_minimal redH x _).mpr
  intro b
  obtain ⟨c,rfl⟩ := LineField.closed_cone f (UpperField.closed_descent h.1) b
  rw [← h'.backward_natural,← AlgHom.comp_apply x]
  exact (backward_minimal redG _ _).mp le_rfl _
end Backward

end
end PhaseTwo.PointField
