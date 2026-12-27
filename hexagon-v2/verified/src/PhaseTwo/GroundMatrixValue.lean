import PhaseTwo.GroundMatrix
import CharTwo.BarScalarRational

/-! # Geometric evaluation of a matrix coefficient defined over K -/
namespace PhaseTwo.GroundSection
noncomputable section
open CharTwo CharTwo.Lattice CharTwo.AffineGroup CharTwo.AffineGroup.Flag.Data
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 650000
variable {K A R : Type} [Field K] [CommRing A] [Algebra K A]
    [CommRing R] [Algebra K R] {G : AffineGroup K A}
    (X : G.AlgebraAction R) (u : R →ₗ[K] K)
variable {L S : Type} [Field L] [Algebra K L] [CommRing S] [Algebra L S]
    {e : R →+* S} (h : Scalar.Extends K L e)
    {Y : (G.extendField L).AlgebraAction S} (he : ∀ x, Y.ρ (e x) = h.coactionMap A (X.ρ x))
    (v : S →ₗ[L] L) (c : L) (hu : ∀ x, algebraMap K L (u x) * c = v (e x))

include hu in
theorem scalar_coefficient (g : (G.extendField L).Point L) (z : R ⊗[K] A) :
    (G.restrictPoint L L g).eval (CharTwo.slice u z) * c =
      v (specialize S g (h.coactionMap A z)) := by
  induction z using TensorProduct.inductionOn with
  | add a b ha hb => rw [map_add,map_add,add_mul,ha,hb,map_add,map_add,map_add]
  | tmul x a =>
    rw [slice_tmul,Algebra.smul_def,map_mul,AlgHom.commutes,G.restrictPoint_eval,
      h.coactionMap_tmul,specialize_simple,map_smul,← hu,smul_eq_mul,mul_comm _ (g.eval _),mul_assoc]

include he hu in
theorem matrix_value (g : (G.extendField L).Point L) (x : R) :
    (G.restrictPoint L L g).eval (matrix X u x) * c = v (Y.act g⁻¹ (e x)) := by
  change (G.restrictPoint L L g)⁻¹.eval (CharTwo.slice u (X.ρ x)) * c =
    v (specialize S g⁻¹ (Y.ρ (e x)))
  rw [← map_inv,he,scalar_coefficient u h v c hu]

end
end PhaseTwo.GroundSection
