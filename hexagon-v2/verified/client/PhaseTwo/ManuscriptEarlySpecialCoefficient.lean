import PhaseTwo.ManuscriptEarlySpecialLowering

/-! # The Lie algebra action from the linear coefficient -/

namespace PhaseTwo.Manuscript.Special
noncomputable section
open CharTwo CharTwo.AffineGroup
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {K R S : Type} [Field K] [CommRing R] [CommRing S] {n : ℕ}

open Polynomial
variable [IsAlgClosed K] [CharP K 2] {A : Type} [CommRing A] [Algebra K A] {G : AffineGroup K A}
  {B : Type} [CommRing B] [Algebra K B] {F : G.Flag}

theorem linear_coefficient {a : F.P} (p : F.Parameter a) (Y : G.AlgebraAction B)
    {x y z : B} (h : ∀ t, Y.act (p.u t) x = x + t • y + t^2 • z) :
    Y.deriv p.vector x = y := by
  apply Representation.dual_ext (K := K)
  intro f
  have he : p.path.eval (Y.rep.coeff f x) = C (f x) + C (f y) * X + C (f z) * X^2 := by
    apply Polynomial.funext
    intro t
    rw [← Point.specializeAt_eval,p.path_at]
    change (G.pointDual (p.u t)).lin _ = _
    rw [Representation.coeff_eval]
    change f (Y.rep.onPoints (p.u t) x) = _
    rw [Y.act_rep]
    rw [h,map_add,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul,
      eval_add,eval_add,eval_mul,eval_mul,eval_pow,eval_C,eval_C,eval_C,eval_X,mul_comm t,mul_comm (t^2)]
  change f (Y.rep.action p.vector.val x) = _
  rw [← Representation.coeff_eval,p.vector_apply,he,coeff_add,coeff_add,
    coeff_C_mul_X_pow,coeff_C_mul_X,coeff_C]
  simp

end
end PhaseTwo.Manuscript.Special
