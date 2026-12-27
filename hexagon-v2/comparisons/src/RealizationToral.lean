import RealizationRank
import CharTwo.LocalRootVelocity

/-! # Adjoint action on the torus tangent and on its own root space

Differentiate the exact torus scaling identity for an ordinary
polynomial parameter. No infinitesimal order-two subgroup is used.
-/

noncomputable section
namespace PhaseTwo.Manuscript.Forms.Realization

open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Lattice CharTwo.Symbol.RationalPath Polynomial
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {L B : Type} [Field L] [CommRing B] [Algebra L B] {H : AffineGroup L B}
  {D : H.Flag} {E : D.Data} {a : D.P} {x y : H.lie}

theorem firstCompose {f : L → L} {c : L} (h : First f 0 c) (p : L[X]) :
    First (fun t => p.eval (f t)) (p.coeff 0) (c * p.coeff 1) := by
  induction p using Polynomial.induction_on with
  | C b =>
    simp only [eval_C,coeff_C,ite_eq_right one_ne_zero,mul_zero]
    exact First.constant _
  | add p q hp hq =>
    simp only [eval_add,coeff_add,mul_add]
    exact hp.add hq
  | monomial n b ih =>
    rw [pow_succ,← mul_assoc,coeff_mul_X_zero,coeff_mul_X,mul_comm c]
    simpa only [eval_mul,eval_X,zero_mul,mul_zero,add_zero] using ih.mul h

variable [Infinite L]

theorem equalVelocity {f : L → H.Point L} (h : HasVelocity f x) (k : HasVelocity f y) : x = y :=
  Subtype.ext (Dual.ext fun z => (h z).unique (k z))

theorem paramCompose (p : D.Parameter a) {f : L → L} {c : L} (h : First f 0 c) :
    HasVelocity (fun t => p.u (f t)) (c • Forms.Parameter.vector p) := by
  intro z
  have hh := firstCompose h (p.path.eval z)
  simp only [coeff_zero_eq_eval_zero,← Point.specializeAt_eval,p.path_at,p.zero,
    Point.one_eval,Algebra.algebraMap_self_apply,← Forms.Parameter.vector_apply] at hh
  exact hh

/-- The displacement of a toral vector by a root group lies on its tangent line. -/
theorem toralDisplacement (p : D.Parameter a) (hx : x ∈ subgroupLie D.T.τ.range) :
    localAd (p.u 1) x - x = (-D.T.dChar a x) • Forms.Parameter.vector p := by
  let T := D.T
  have h := T.line_velocity hx
  let c := fun t => (character a (T.line x t) : L)
  have hc : First c 1 (T.dChar a x) := by
    have ht := h (T.charLift a)
    simp only [T.charLift_eval,T.charLift_origin] at ht
    exact ht
  have h' : First (fun t => 1 - c t) 0 (-T.dChar a x) := by
    have he := (First.constant (1 : L)).add ((First.constant (-1 : L)).mul hc)
    simpa only [neg_one_mul,mul_zero,add_zero,zero_add,add_neg_cancel,sub_eq_add_neg] using he
  have hk := (paramCompose p h').mul h
  have hf : (fun t => p.u (1 - c t) * T.τ (T.line x t)) =
      (fun t => p.u 1 * T.τ (T.line x t) * (p.u 1)⁻¹) := by
    funext t
    rw [sub_eq_add_neg,p.add,← Forms.Parameter.inv,mul_assoc,mul_assoc]
    have he : (p.u (c t))⁻¹ * T.τ (T.line x t) = T.τ (T.line x t) * (p.u 1)⁻¹ := by
      have hm := p.scales (T.line x t) 1
      rw [mul_one] at hm
      rw [show p.u (c t) = T.τ (T.line x t) * p.u 1 * (T.τ (T.line x t))⁻¹ from hm.symm]
      simp only [mul_inv_rev,inv_inv,mul_assoc,inv_mul_cancel,mul_one]
    rw [he]
  rw [hf] at hk
  exact sub_eq_iff_eq_add.mpr (equalVelocity (h.conj _) hk)

theorem parameterFixed (g : Geometry E) (ha : a ∈ E.roots) (p : D.Parameter a)
    (hx : D.T.Weight a x) (s : L) : localAd (p.u s) x = x := by
  obtain ⟨q,rfl⟩ := g.lift (g.positive ha) hx
  have h (t : L) : Commute (p.u s) (q.u t) := by
    apply Flag.Parameter.commutes
    intro i j hi hj v hv
    rw [← add_smul,← Nat.cast_add] at hv
    exact g.support.multiple g.reduced ha _ (by omega) _ hv
  have hv := Forms.Parameter.velocity q 1
  rw [one_smul] at hv
  have hh := hv.conj (p.u s)
  have eq : (fun t => p.u s * q.u (1*t) * (p.u s)⁻¹) = (fun t => q.u (1*t)) :=
    funext fun t => by rw [(h _).eq,mul_inv_cancel_right]
  rw [eq] at hh
  exact equalVelocity hh hv

#print axioms toralDisplacement
#print axioms parameterFixed

end PhaseTwo.Manuscript.Forms.Realization
