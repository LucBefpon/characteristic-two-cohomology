import PhaseTwo.GaloisVectorEquiv
import PhaseTwo.GaloisCommutantEvaluation

/-! # The stabilizer field acts on the ground piece by commutant operators -/

namespace PhaseTwo.GaloisBlock
noncomputable section
open CharTwo
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 560000
variable {K E R I : Type} [Field K] [Field E] [Algebra K E] [CommRing R] [Algebra K R]

namespace System
variable (s : System K E R I)
open GaloisAction
variable [FiniteDimensional K E] [IsGalois K E]

/-- The scalar action, transported from the fixed space back to the actual ground piece. -/
def fieldAction (i : I) : s.field i →ₐ[K] Module.End K (s.piece (s.index i)) :=
  ((s.fixedEquiv i).symm.conjAlgEquiv K).toAlgHom.comp (Algebra.lsmul K K (s.fixedSpace i))

theorem fieldAction_apply (i : I) (a : s.field i) (x : s.piece (s.index i)) :
    s.fieldAction i a x = (s.fixedEquiv i).symm (a • s.fixedEquiv i x) := rfl

theorem fixedEquiv_fieldAction (i : I) (a : s.field i) (x : s.piece (s.index i)) :
    s.fixedEquiv i (s.fieldAction i a x) = a • s.fixedEquiv i x :=
  (s.fixedEquiv i).apply_symm_apply _

theorem fieldAction_injective (i : I) : Function.Injective (s.fieldAction i) := by
  have : Nontrivial (s.piece (s.index i)) :=
    Submodule.nontrivial_iff_ne_bot.mpr (s.piece_ne _)
  exact (s.fieldAction i).injective

variable {C : Subalgebra K (Module.End K R)} (hC : s.Commutant C)
include hC

omit [FiniteDimensional K E] in
theorem readFixed_evaluation (i : I) (T : C) (x : R) :
    s.readFixed i (T.val x) = s.evaluation hC i T • s.readFixed i x :=
  Subtype.ext (LinearMap.congr_fun (s.evaluation_pr hC i T) ((1:E) ⊗ₜ[K] x))

theorem commutant_preserves_piece (a : s.Index) (T : C) (x : s.piece a) :
    T.val x.val ∈ s.piece a := by
  rw [s.mem_piece,← LinearMap.comp_apply,s.commutant_commutes hC (s.projection_mem hC a) T.property,
    LinearMap.comp_apply,(s.mem_piece _ _).mp x.property]

theorem fixedEquiv_evaluation (i : I) (T : C) (x : s.piece (s.index i)) :
    s.fixedEquiv i ⟨T.val x.val,s.commutant_preserves_piece hC _ T x⟩ =
      s.evaluation hC i T • s.fixedEquiv i x := s.readFixed_evaluation hC i T x.val

theorem fieldAction_evaluation (i : I) (T : C) (x : s.piece (s.index i)) :
    (s.fieldAction i (s.evaluation hC i T) x).val = T.val x.val := by
  rw [s.fieldAction_apply,← s.fixedEquiv_evaluation hC i T x,LinearEquiv.symm_apply_apply]

/-- The image of the commutant consists of precisely the scalars in the label field. -/
theorem fieldAction_range (i : I) (P : Module.End K (s.piece (s.index i))) :
    P ∈ (s.fieldAction i).range ↔ ∃ T : C, ∀ x : s.piece (s.index i), (P x).val = T.val x.val := by
  constructor
  · rintro ⟨a,rfl⟩
    obtain ⟨T,rfl⟩ := s.evaluation_surjective hC i a
    exact ⟨T,s.fieldAction_evaluation hC i T⟩
  rintro ⟨T,ht⟩
  exact ⟨s.evaluation hC i T,LinearMap.ext fun x =>
    Subtype.ext ((s.fieldAction_evaluation hC i T x).trans (ht x).symm)⟩

end System
end
end PhaseTwo.GaloisBlock
