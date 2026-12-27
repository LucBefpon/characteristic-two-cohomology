import RealizationPinAdjoint
import RealizationTangent

/-! # The Lie commutator in the normalization of the release Pin

Differentiate the equality obtained by moving the inverse point to
the right. First coefficients on the two sides are convolutions in
opposite orders. The antidiagonal quadratic term contributes nothing.
-/
noncomputable section
namespace PhaseTwo.Manuscript.Forms.Comparison
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Symbol CharTwo.Lattice Realization
set_option autoImplicit false
set_option maxHeartbeats 850000

variable {L B : Type} [Field L] [CommRing B] [Algebra L B] {H : AffineGroup L B}
  {D : H.Flag} {E : D.Data}
  [CharZero L] [IsAlgClosed L] {a b : D.P} {v w : H.lie}
open Polynomial
open Construction (comm)

theorem pin_bracket (g : Geometry E) (ha : a ∈ E.roots) (p : Pin E a) :
    comm (Forms.Parameter.vector p.plus) (Forms.Parameter.vector p.minus) = toral E a := by
  let e := Forms.Parameter.vector p.plus
  let f := Forms.Parameter.vector p.minus
  let h := toral E a
  have rel (z : Lˣ) : H.pointDual (p.minus.u z) * e.val =
      e.val * H.pointDual (p.minus.u z) -
      (z : L) • (h.val * H.pointDual (p.minus.u z)) -
      (z : L)^2 • (f.val * H.pointDual (p.minus.u z)) := by
    have he := congrArg Subtype.val (pin_lower g ha p z)
    rw [localAd_dual] at he
    have hh := congrArg (fun u => u * H.pointDual (p.minus.u z)) he
    rw [mul_assoc _ (H.pointDual _),← map_mul,inv_mul_cancel,map_one,mul_one] at hh
    simp only [Submodule.coe_sub,Submodule.coe_smul_of_tower,sub_mul,smul_mul_assoc] at hh
    exact hh
  apply Subtype.ext
  apply Dual.ext
  intro u
  let r (v : H.lie) := CharTwo.slice v.val.lin (H.Δ u)
  let l := Bar.FiniteGroup.slice e.val.lin (H.Δ u)
  have he : p.minus.path.eval l = p.minus.path.eval (r e) -
      X * p.minus.path.eval (r h) - X^2 * p.minus.path.eval (r f) := by
    apply poly_units_ext
    intro z
    simp only [eval_sub,eval_mul,eval_pow,eval_X,← Point.specializeAt_eval,p.minus.path_at]
    change (H.pointDual _).lin l =
      (H.pointDual _).lin (r e) - _ * (H.pointDual _).lin (r h) -
      _ * (H.pointDual _).lin (r f)
    unfold l r
    rw [← H.dual_left,rel,← H.dual_right,← H.dual_right,← H.dual_right]
    rfl
  have h0 : (p.minus.path.eval (r h)).coeff 0 = h.val.lin u := by
    rw [coeff_zero_eq_eval_zero,← Point.specializeAt_eval,p.minus.path_at,p.minus.zero,
      Point.one_eval,Algebra.algebraMap_self_apply]
    change (1 : H.Dual).lin (r h) = _
    unfold r
    rw [← H.dual_right,mul_one]
  have hh := congrArg (fun q : L[X] => q.coeff 1) he
  rw [coeff_sub,coeff_sub,coeff_X_mul,h0,coeff_X_pow_mul',ite_eq_right (by decide : ¬ 2 ≤ 1),
    sub_zero,← Forms.Parameter.vector_apply,← Forms.Parameter.vector_apply] at hh
  change (e.val*f.val-f.val*e.val).lin u = h.val.lin u
  rw [Dual.lin_sub,LinearMap.sub_apply,H.dual_right,H.dual_left]
  exact sub_eq_iff_eq_add.mpr ((sub_eq_iff_eq_add.mp hh.symm).trans (add_comm _ _))

omit [CharZero L] [IsAlgClosed L] in
theorem comm_weight (hv : D.T.Weight a v) (hw : D.T.Weight b w) :
    D.T.Weight (a+b) (comm v w) := by
  intro t
  apply Subtype.ext
  rw [localAd_dual,character_add,Units.val_mul,Submodule.coe_smul_of_tower]
  let z := H.pointDual (D.T.τ t)
  have h (a b : D.P) (v w : H.lie) (hv : D.T.Weight a v) (hw : D.T.Weight b w) :
      z * (v.val*w.val) * H.pointDual (D.T.τ t)⁻¹ =
        ((character a t : L)*(character b t : L)) • (v.val*w.val) := by
    unfold z
    rw [← mul_assoc,D.T.weight_dual hv,smul_mul_assoc,mul_assoc v.val,D.T.weight_dual hw,
      mul_smul_comm,smul_mul_assoc,smul_mul_assoc,mul_assoc v.val,mul_assoc w.val,
      ← map_mul,mul_inv_cancel,map_one,mul_one,smul_smul]
  change z * (v.val*w.val-w.val*v.val) * _ = _ • (v.val*w.val-w.val*v.val)
  rw [mul_sub,sub_mul,h _ _ _ _ hv hw,h _ _ _ _ hw hv,mul_comm (character b t : L),smul_sub]

#print axioms pin_bracket
#print axioms comm_weight
end PhaseTwo.Manuscript.Forms.Comparison
