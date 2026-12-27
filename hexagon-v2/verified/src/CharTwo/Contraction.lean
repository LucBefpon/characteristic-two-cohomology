import CharTwo.ConeAction

/-!
# The infinitesimal adjoint action is null-homotopic

Contraction by a tangent vector is the constant derivation on the
polynomial cochain algebra. Polarizing the convolution square computes
the sum dι + ιd on all linear coordinates, hence on the full algebra.
-/
namespace CharTwo.AffineGroup
open MvPolynomial
open scoped TensorProduct
open Algebra.TensorProduct
noncomputable section
set_option autoImplicit false
variable {K A B : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    (G : AffineGroup K A)

theorem adj_slope (v : G.lie) (L : A →ₗ[K] B) :
    (G.slope v).comp (G.adj (G.input B) ((includeLeft (B := A)).toLinearMap.comp L)) =
      G.conv L (G.scalarLie B v) + G.conv (G.scalarLie B v) L := by
  let W := (includeLeft (R := K) (S := K) (A := B) (B := A)).toLinearMap.comp L
  have he : (G.atOne B).toLinearMap.comp W = L :=
    LinearMap.ext fun a => product_left _ _ (L a)
  have hz : (G.slope v).comp W = 0 := by
    ext a
    change Bar.FiniteGroup.slice v.val.lin (L a ⊗ₜ[K] (1 : A)) = 0
    rw [Bar.FiniteGroup.slice_simple, Dual.Primitive.one v.property, zero_smul]
  have ho : (G.atOne B).toLinearMap.comp (G.input B).eval.toLinearMap =
      (1 : G.Point B).eval.toLinearMap :=
    congrArg (fun x : G.Point B => x.eval.toLinearMap) G.atOne_input
  have hi : (G.atOne B).toLinearMap.comp ((G.input B)⁻¹).eval.toLinearMap =
      (1 : G.Point B).eval.toLinearMap := by
    have e : Point.extend (G.atOne B) (G.input B)⁻¹ = 1 := by rw [map_inv, atOne_input, inv_one]
    exact congrArg (fun x : G.Point B => x.eval.toLinearMap) e
  change (G.slope v).comp (G.adj (G.input B) W) = _
  rw [adj, slope_conv, G.conv_extend, slope_conv, he, hz, ho, hi, G.slope_input,
    G.slope_input_inv, one_conv, one_conv, zero_add, conv_one]

omit [CharP K 2] in
theorem deriv_conv (D : Derivation K B B) (u w : A →ₗ[K] B) :
    D.toLinearMap.comp (G.conv u w) =
      G.conv u (D.toLinearMap.comp w) + G.conv (D.toLinearMap.comp u) w := by
  ext a
  rw [LinearMap.comp_apply, LinearMap.add_apply, conv_apply, conv_apply, conv_apply]
  generalize G.Δ a = t
  induction t using TensorProduct.inductionOn with
  | add t s ht hs => simp only [map_add, ht, hs, add_add_add_comm]
  | tmul a b =>
    change D (pair u w _) = _
    rw [pair_tmul, pair_tmul, pair_tmul, Derivation.leibniz, smul_eq_mul, smul_eq_mul,
      mul_comm (w b)]
    rfl

variable [Algebra.FiniteType K A]

def contract (v : G.lie) : Derivation K G.Q G.Q :=
  mkDerivation K (fun i => C (G.lieBasis.repr v i))

@[simp] theorem contract_X (v : G.lie) (i : G.Index) :
    G.contract v (X i) = C (G.lieBasis.repr v i) := mkDerivation_X _ _ _

theorem contract_linear (v : G.lie) :
    (G.contract v).toLinearMap.comp G.linearJet = G.scalarLie G.Q v := by
  apply LinearMap.ext
  intro a
  change G.contract v (G.linearJet a) = algebraMap K G.Q (v.val.lin a)
  rw [G.linearJet_expand, map_sum]
  simp only [Derivation.leibniz, Derivation.map_algebraMap, mul_zero, zero_add, smul_eq_mul,
    contract_X, C_eq_algebraMap, ← map_mul, ← map_sum]
  congr 1
  have h := congrArg (G.jetCovector a) (G.lieBasis.sum_repr v)
  simp only [map_sum, map_smul, smul_eq_mul, jetCovector_apply] at h
  exact (Finset.sum_congr rfl fun _ _ => mul_comm _ _).trans h

/-- Adjoint action and the polarized restricted square have the same
value on the universal linear coordinates. -/
theorem infinitesimal_linear (v : G.lie) (a : A) :
    G.adjoint.deriv v (G.linearJet a) = G.contract v (G.polyD.d (G.linearJet a)) := by
  change G.slope v (G.vector G.adjCoact a) = _
  rw [adjCoact_vector, G.linearJet_square]
  change ((G.slope v).comp (G.adj (G.input G.Q)
    ((includeLeft (B := A)).toLinearMap.comp G.linearJet))) a =
      ((G.contract v).toLinearMap.comp (G.conv G.linearJet G.linearJet)) a
  rw [G.adj_slope, G.deriv_conv, G.contract_linear]

set_option maxHeartbeats 700000 in
theorem cartan_identity (v : G.lie) (p : G.Q) :
    G.adjoint.deriv v p = G.polyD.d (G.contract v p) + G.contract v (G.polyD.d p) := by
  have lin (i : G.Index) :
      G.adjoint.deriv v (X i) = G.polyD.d (G.contract v (X i)) + G.contract v (G.polyD.d (X i)) := by
    rw [contract_X, C_eq_algebraMap, Derivation.map_algebraMap, zero_add,
      ← G.linearJet_coordLift, infinitesimal_linear]
  induction p using MvPolynomial.induction_on with
  | C c => simp only [C_eq_algebraMap, Derivation.map_algebraMap, map_zero, add_zero]
  | add p q hp hq =>
    simp only [map_add, hp, hq]
    exact add_add_add_comm _ _ _ _
  | mul_X p i hp =>
    simp only [Derivation.leibniz, smul_eq_mul, map_add, hp, lin]
    have h₁ := twice K (G.polyD.d p * G.contract v (X i))
    have h₂ := twice K (G.polyD.d (X i) * G.contract v p)
    calc
      _ = _ + (G.polyD.d p * G.contract v (X i) + G.polyD.d p * G.contract v (X i)) +
          (G.polyD.d (X i) * G.contract v p + G.polyD.d (X i) * G.contract v p) :=
        by rw [h₁, h₂, add_zero, add_zero]
      _ = _ := by ring

theorem infinitesimal_boundary (v : G.lie) (z : G.polyD.cycles) :
    G.adjoint.deriv v z.val = G.polyD.d (G.contract v z.val) := by
  rw [G.cartan_identity, G.polyD.d_cycle, map_zero, add_zero]

end
end CharTwo.AffineGroup
