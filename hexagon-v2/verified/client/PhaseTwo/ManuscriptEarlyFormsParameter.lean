import PhaseTwo.ManuscriptEarlyFormsCharts
import CharTwo.SymbolPathAdditive

/-! # Root vector calculus for ordinary polynomial parameters -/

namespace PhaseTwo.Manuscript.Forms
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Lattice CharTwo.Symbol
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {L B : Type} [Field L] [CommRing B] [Algebra L B] {H : AffineGroup L B}
  {D : H.Flag} {E : D.Data}

open Polynomial Symbol.RationalPath
namespace Parameter
variable [Infinite L] {a : D.P} (p : D.Parameter a)

def vector : H.lie :=
  Path.tangent p.scaled (by decide : 0 < 1) (Path.first_flat _)

theorem vector_apply (x : B) :
    (vector p).val.lin x = (p.path.eval x).coeff 1 := rfl

theorem velocity (c : L) : HasVelocity (fun t => p.u (c*t)) (c • vector p) := by
  intro x
  have he : (fun t => (p.u (c*t)).eval x) =
      (fun t => ((p.path.eval x).comp (C c * X)).eval t) := by
    funext t
    rw [eval_comp,eval_mul,eval_C,eval_X,← Point.specializeAt_eval,p.path_at]
  rw [he]
  have h := First.polynomial ((p.path.eval x).comp (C c * X))
  rw [coeff_zero_eq_eval_zero,eval_comp,eval_mul,eval_X,mul_zero,← Point.specializeAt_eval,
    p.path_at,p.zero,Point.one_eval,Algebra.algebraMap_self_apply,comp_C_mul_X_coeff,pow_one,
    ← vector_apply,mul_comm _ c] at h
  exact h

omit [Infinite L] in
theorem inv (u : L) : (p.u u)⁻¹ = p.u (-u) :=
  inv_eq_of_mul_eq_one_right (by rw [← p.add,add_neg_cancel,p.zero])

end Parameter

end
end PhaseTwo.Manuscript.Forms
