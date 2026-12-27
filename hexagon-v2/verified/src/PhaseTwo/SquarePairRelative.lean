import PhaseTwo.SquarePairMap
import PhaseTwo.DRelative

/-! # Comparison on the full twists over an arbitrary field -/
namespace PhaseTwo.SquarePair
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.Extension.TangentAndRees
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 750000
open Criteria
variable {K A : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] {G : AffineGroup K A} (red : G.Reductive)
variable {R : Type} [CommRing R] [Algebra K R]

theorem after_exp_gen (b : G.Involutions) :
    after_exp red (Relative.gen K _ b) = forward red b := by
  let v := frobenius_invariants (G.involutionAction red.smooth) (Relative.gen K _ b)
  let a := (splitting red).symm (red.tateEvaluation.symm v)
  have e : a = fromGroup red b := by
    apply group_injective red
    rw [group_lift]
    change G.evalT (splitting red ((splitting red).symm (red.tateEvaluation.symm v))) = _
    rw [AlgEquiv.apply_symm_apply,evalT_eq_tateEvaluation red,AlgEquiv.apply_symm_apply]
    exact Relative.pull_gen K _ b
  exact congrArg (onCone red) e

theorem after_psi_gen (a : G.Cone) :
    after_psi red (Relative.gen K _ a) = backward red a := by
  let v := frobenius_invariants (G.coneAction red.smooth) (Relative.gen K _ a)
  have e : red.extEvaluation.symm v = fromCone red a := by
    apply cone_injective red
    rw [cone_lift]
    change (red.extEvaluation (red.extEvaluation.symm v)).val = a^2
    rw [AlgEquiv.apply_symm_apply]
    exact Relative.pull_gen K _ a
  exact congrArg (onGroup red) e

variable {red} {x : G.Cone →ₐ[K] R} {y : G.Involutions →ₐ[K] R}

theorem Paired.after_exp_eq (h : Paired red x y) :
    x.comp (after_exp red) = y.comp (Relative.pull K _) := by
  apply AlgHom.ext
  intro z
  let v := frobenius_invariants (G.involutionAction red.smooth) z
  let a := (splitting red).symm (red.tateEvaluation.symm v)
  change x (onCone red a) = y v.val
  rw [h]
  change y (G.evalT (splitting red ((splitting red).symm (red.tateEvaluation.symm v)))) = _
  rw [AlgEquiv.apply_symm_apply,evalT_eq_tateEvaluation red,AlgEquiv.apply_symm_apply]

theorem Paired.after_psi_eq (h : Paired red x y) :
    y.comp (after_psi red) = x.comp (Relative.pull K _) := by
  apply AlgHom.ext
  intro z
  let v := frobenius_invariants (G.coneAction red.smooth) z
  change y (onGroup red (red.extEvaluation.symm v)) = x v.val
  rw [← h]
  change x (red.extEvaluation (red.extEvaluation.symm v)).val = _
  rw [AlgEquiv.apply_symm_apply]

variable [IsReduced R]

theorem paired_iff_after_exp :
    Paired red x y ↔ x.comp (after_exp red) = y.comp (Relative.pull K _) := by
  refine ⟨Paired.after_exp_eq,fun he => paired_iff_forward.mpr fun b => ?_⟩
  rw [← after_exp_gen,← AlgHom.comp_apply,he,AlgHom.comp_apply,Relative.pull_gen,map_pow]

theorem paired_iff_after_psi :
    Paired red x y ↔ y.comp (after_psi red) = x.comp (Relative.pull K _) := by
  refine ⟨Paired.after_psi_eq,fun he => paired_iff_backward.mpr fun a => ?_⟩
  rw [← after_psi_gen,← AlgHom.comp_apply,he,AlgHom.comp_apply,Relative.pull_gen,map_pow]

end
end PhaseTwo.SquarePair
