import PhaseTwo.FrobeniusActionScalar
import CharTwo.CartanAlgebra
import CharTwo.Untwist

/-! # Evaluation of functions on the twisted group at geometric points -/
namespace PhaseTwo.GroundSection
noncomputable section
open CharTwo CharTwo.Lattice CharTwo.AffineGroup CharTwo.AffineGroup.Flag.Data
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 650000
variable {K A : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
  {G : AffineGroup K A} {L : Type} [Field L] [Algebra K L]

def points (G : AffineGroup K A) (L : Type) [Field L] [Algebra K L] :
    L ⊗[K] Relative.Twist K A →ₐ[L] ((G.extendField L).Point L → L) :=
  (G.extendField L).regular.comp (G.relativeFrobenius.scalarExtension L).pull

def evaluate (G : AffineGroup K A) (L : Type) [Field L] [Algebra K L] :
    Relative.Twist K A →ₐ[K] ((G.extendField L).Point L → L) :=
  ((points G L).restrictScalars K).comp Algebra.TensorProduct.includeRight

theorem evaluate_apply (f : Relative.Twist K A) (g : (G.extendField L).Point L) :
    evaluate G L f g = (G.frobeniusTwist.restrictPoint L L
      ((G.relativeFrobenius.scalarExtension L).point g)).eval f := rfl

theorem points_one (f : Relative.Twist K A) :
    points G L ((1:L) ⊗ₜ[K] f) = evaluate G L f := rfl

theorem points_injective [CharP L 2] [Algebra.FiniteType K A] [IsAlgClosed L] (s : G.Smooth) :
    Function.Injective (points G L) := by
  intro f h he
  apply FrobeniusAction.scalar_injective L _ (G.relativeFrobenius_injective s)
  apply (G.extendField L).separating_of_smooth (s.extendField L)
  exact congrFun he

theorem evaluate_injective [CharP L 2] [Algebra.FiniteType K A] [IsAlgClosed L] (s : G.Smooth) :
    Function.Injective (evaluate G L) := by
  intro f g he
  apply (Scalar.Extends.original K L (Relative.Twist K A)).injective
  exact points_injective s he

variable [IsAlgClosed L] [CharP L 2]

theorem points_square (f : L ⊗[K] Relative.Twist K A) :
    ∃ x : L ⊗[K] A, ∀ g, points G L f g = (G.extendField L).regular x g ^ 2 := by
  have h : (G.relativeFrobenius.scalarExtension L).pull f ∈
      (G.relativeFrobenius.scalarExtension L).pull.range := ⟨f,rfl⟩
  rw [← FrobeniusAction.scalar_image L G,relativeFrobenius_range,mem_squares_iff] at h
  obtain ⟨x,hx⟩ := h
  refine ⟨x,fun g => ?_⟩
  rw [points,AlgHom.comp_apply,← hx,map_pow,Pi.pow_apply]

end
end PhaseTwo.GroundSection
