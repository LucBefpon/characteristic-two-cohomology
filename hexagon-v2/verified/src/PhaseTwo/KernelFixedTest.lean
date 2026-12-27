import CharTwo.VertexSchemeAlgebra
import CharTwo.CentralInvariants

/-! # Invariance under a scheme kernel in terms of the rational module -/
namespace PhaseTwo.KernelExact
noncomputable section
open CharTwo CharTwo.AffineGroup
open Algebra.TensorProduct
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 650000

variable {K A B : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
  {H : AffineGroup K A} {G : AffineGroup K B} {π : H.Hom G}
  {R S : Type} [CommRing R] [Algebra K R] [CommRing S] [Algebra K S]
  {X : H.AlgebraAction R} {Y : H.AlgebraAction S}

theorem test_fixed (π : H.Hom G) (X : H.AlgebraAction R) (x : R) :
    x ∈ π.kernelFixed X ↔ ∀ (D : Type) [CommRing D] [Algebra K D] (g : H.Point D),
      π.point g = 1 → X.rep.onTest D g (1 ⊗ₜ[K] x) = 1 ⊗ₜ[K] x := by
  constructor
  · intro h D _ _ g hg
    let j : D →ₐ[K] D ⊗[K] R := includeLeft
    have he : π.point (Point.extend j g) = 1 := by
      change Point.extend j (π.point g) = 1
      rw [hg,map_one]
    have ht := X.extension_detect (AlgHom.id K D) g ((1 : D) ⊗ₜ[K] x)
    rw [productMap_apply_tmul,map_one,one_mul,h _ _ _ he,TensorProduct.map_tmul] at ht
    exact ht.symm
  intro h D _ _ p g hg
  have ht := X.extension_point (AlgHom.id K D) p g ((1 : D) ⊗ₜ[K] x)
  rw [productMap_apply_tmul,map_one,one_mul,TensorProduct.map_tmul] at ht
  change X.point p g x = LinearMap.liftBaseChange D p.toLinearMap
    (X.rep.onTest D g (1 ⊗ₜ[K] x)) at ht
  rw [h D _ hg,LinearMap.liftBaseChange_tmul,one_smul] at ht
  exact ht

theorem stable (π : H.Hom G) (X : H.AlgebraAction R) (g : H.Point K)
    (x : R) (hx : x ∈ π.kernelFixed X) :
    X.rep.onPoints g x ∈ π.kernelFixed X := by
  rw [test_fixed] at hx ⊢
  intro D _ _ c hc
  let b := base D g
  have h : π.point (b⁻¹*c*b) = 1 := by rw [map_mul,map_mul,map_inv,hc,mul_one,inv_mul_cancel]
  have hh := congrArg (X.rep.onTest D b) (hx D _ h)
  rw [← mul_apply_eq_comp,← map_mul,← mul_assoc,← mul_assoc,mul_inv_cancel,
    one_mul,map_mul,mul_apply_eq_comp] at hh
  rw [← Representation.onTest_base]
  exact hh

end
end PhaseTwo.KernelExact
