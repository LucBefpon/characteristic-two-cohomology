import PhaseTwo.HeightSize

/-! # A height row and a simultaneous height and cohomological degree -/
namespace PhaseTwo.CohomologyHeight
noncomputable section
open CharTwo CharTwo.AffineGroup HeightField HeightGraded
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 700000

variable {K R : Type} [Field K] [CommRing R] [Algebra K R]

variable {L B : Type} [Field L] [Algebra K L] [CharP L 2] [IsAlgClosed L]
    [CommRing B] [Algebra L B] [Algebra.FiniteType L B]
    {G : AffineGroup L B} {F : G.Flag} {d : F.Data}
    {X : G.AlgebraAction (L ⊗[K] R)}
    {J : ℤ → Submodule K R} {P : ℕ → Submodule K R}
    (red : G.Reductive)
    (u : Presentation red.smooth d X (fun m => (J m).baseChange L)
      (fun q => (P q).baseChange L))

include u

theorem row_size (m : ℤ) :
    Module.Finite K (J m) ∧ Module.finrank K (J m) =
      ∑ i ∈ (d.orderLabels red).row m, Module.finrank L (d.nabla i.val) := by
  apply labels_size d (d.ext_character red).finite_sections u.equiv
  intro z
  rw [d.sectionSupport_row]
  change d.sectionEquiv (d.sectionEquiv.symm _) ∈ d.cartanPiece d.height m ↔ _
  rw [AlgEquiv.apply_symm_apply]
  exact u.row m z

theorem joint_size (m : ℤ) (q : ℕ) :
    Module.Finite K ↥(J m ⊓ P q) ∧ Module.finrank K ↥(J m ⊓ P q) =
      ∑ i ∈ (d.orderLabels red).jointRow m q, Module.finrank L (d.nabla i.val) := by
  apply labels_size d (d.ext_character red).finite_sections u.equiv
  intro z
  rw [d.support_joint,Submodule.mem_inf,tensor_inter]
  change (d.sectionEquiv (d.sectionEquiv.symm _) ∈ d.cartanPiece d.height m ∧
    d.sectionEquiv (d.sectionEquiv.symm _) ∈ d.cartanPiece d.degree q) ↔ _
  rw [AlgEquiv.apply_symm_apply,u.row,u.degree]
  rfl

end
end PhaseTwo.CohomologyHeight
