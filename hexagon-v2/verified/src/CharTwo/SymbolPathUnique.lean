import CharTwo.SymbolRootDimension
import CharTwo.SymbolPolynomialPath

/-!
# Uniqueness along a reduced root line

A nonzero multiple of a signed root of order at least two cannot
occur in the tangent space. Two equivariant paths with the same
tangent therefore agree to all orders.
-/
namespace CharTwo.AffineGroup.Flag
open Polynomial Point
noncomputable section
set_option autoImplicit false

variable {K A : Type} [Field K] [CommRing A] [Algebra K A]
    {G : AffineGroup K A} {F : G.Flag} {d : F.Data} {a : F.P}
    {P Q : G.Point K[X]}

namespace Path

theorem Scaled.inverse (h : Scaled F a P) : Scaled F a P⁻¹ where
  center := by rw [map_inv,h.center,inv_one]
  scaling t x := by rw [map_inv,map_inv,← h.scaling,mul_inv_rev,mul_inv_rev,inv_inv,mul_assoc]

theorem first_flat (P : G.Point K[X]) : Flat P 1 := fun _ _ hn hi => by omega

theorem Scaled.first_product (h : Scaled F a P) (k : Scaled F a Q) (x : A) :
    ((P*Q).eval x).coeff 1 = (P.eval x).coeff 1 + (Q.eval x).coeff 1 :=
  h.product_coeff k (by decide) (first_flat _) _

variable [Infinite K]

theorem Scaled.unique (h : Scaled F a P) (k : Scaled F a Q)
    (hs : d.RootSupport) (hr : d.NoDouble) (ha : a ∈ d.signedRoots)
    (he : ∀ x, (P.eval x).coeff 1 = (Q.eval x).coeff 1) : P = Q := by
  have hw := h.mul k.inverse
  have hf : Flat (P*Q⁻¹) 2 := by
    apply extend_flat (by decide) (first_flat _)
    intro x
    rw [h.first_product k.inverse,he,← k.first_product k.inverse,mul_inv_cancel,Point.one_eval,
      Polynomial.algebraMap_eq,coeff_C,ite_eq_right one_ne_zero]
  have hn := tangent_weight hw (by decide : 0 < 2) hf
  have hz : tangent hw (by decide : 0 < 2) hf = 0 := by
    rcases (d.mem_signedRoots _).mp ha with h₁|h₂
    · exact hs.multiple hr h₁ _ (by decide) _ hn
    obtain ⟨g,hg⟩ := d.reflection_normalizes _ h₂
    have hh := Implements.adjoint hg hn
    have hneg : d.rootReflection (-a) a = -a := by
      have hu := d.reflection_neg _ h₂
      rw [map_neg,neg_neg] at hu
      rw [← neg_neg (d.rootReflection (-a) a),hu]
    rw [map_smul,hneg] at hh
    apply (localAdEquiv g).map_eq_zero_iff.mp
    exact hs.multiple hr h₂ _ (by decide) _ hh
  apply mul_inv_eq_one.mp
  exact hw.identity hs (d.signedRoot_ne ⟨_,ha⟩)
    (extend_flat (by decide) hf fun x => congrArg (fun v : G.lie => v.val.lin x) hz)

end Path
end
end CharTwo.AffineGroup.Flag
