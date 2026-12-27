import PhaseTwo.HeightConjugateDimension
import PhaseTwo.LineFieldGeometric
import PhaseTwo.ABDimensionKernel

/-! # Scalar extension of the restricted Lie algebra and the adjoint operators -/
namespace PhaseTwo.KernelField
noncomputable section
open CharTwo CharTwo.AffineGroup
open CharTwo.AstraSprint.Lines CharTwo.Extension.Integration
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 760000

open HeightConjugate LineField CharTwo.Extension.OrbitGeometry
variable {K A : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] {G : AffineGroup K A}
    (L : Type) [Field L] [Algebra K L] [CharP L 2]

def lieEquiv (G : AffineGroup K A) (L : Type) [Field L] [Algebra K L] :
    L ⊗[K] G.lie ≃ₗ[L] (G.extendField L).lie :=
  (G.tangentBaseChange L).trans
    (LinearEquiv.ofBijective (restrictLie G L) (restrictLie_bijective G L)).symm

def vector (x : G.lie) : (G.extendField L).lie :=
  lieEquiv G L (1 ⊗ₜ[K] x)

omit [CharP L 2] in
theorem vector_eval (x : G.lie) (a : A) :
    (vector L x).val.lin (1 ⊗ₜ[K] a) = algebraMap K L (x.val.lin a) := by
  let e := LinearEquiv.ofBijective (restrictLie G L) (restrictLie_bijective G L)
  have h : restrictLie G L (vector L x) = G.extendTangent L (1 ⊗ₜ[K] x) :=
    e.apply_symm_apply _
  rw [← restrictLie_eval,h,G.extendTangent_tmul,one_smul]
  rfl

omit [CharP L 2] in
theorem vector_injective : Function.Injective (vector (G := G) L) := by
  intro x y h
  apply Subtype.ext
  apply Dual.ext
  intro a
  apply (algebraMap K L).injective
  rw [← vector_eval,← vector_eval,h]

omit [CharP L 2] [CharP K 2] [Algebra.FiniteType K A] in
theorem vector_ext {x y : (G.extendField L).lie}
    (h : ∀ a : A, x.val.lin (1 ⊗ₜ[K] a) = y.val.lin (1 ⊗ₜ[K] a)) : x = y :=
  (restrictLie_bijective G L).injective (Subtype.ext (LinearMap.ext h))

omit [CharP L 2] in
theorem vector_conv (x y : G.lie) (a : A) :
    ((vector L x).val * (vector L y).val).lin (1 ⊗ₜ[K] a) =
      algebraMap K L ((x.val * y.val).lin a) := by
  rw [Dual.lin_mul,Dual.lin_mul]
  have h (z : G.lie) (b : A) : (vector L z).val.lin (1 ⊗ₜ[K] b) =
      ((Algebra.ofId K L).toLinearMap.comp z.val.lin) b := vector_eval L z b
  rw [G.restrict_conv L (h x) (h y),← G.conv_extend]
  rfl

theorem vector_rsq (x : G.lie) :
    (G.extendField L).rsq (vector L x) = vector L (G.rsq x) := by
  apply vector_ext
  intro a
  rw [vector_eval]
  exact vector_conv L x x a

theorem vector_ad (x y : G.lie) :
    (G.extendField L).model.ad (vector L x) (vector L y) = vector L (G.model.ad x y) := by
  apply vector_ext
  intro a
  rw [vector_eval,model_ad,model_ad,Dual.lin_add,Dual.lin_add,
    LinearMap.add_apply,LinearMap.add_apply,vector_conv,vector_conv,map_add]

omit [CharP K 2] [Algebra.FiniteType K A] [CharP L 2] in
theorem localAd_lin (g : G.Point K) (x : G.lie) :
    (localAd g x).val.lin = G.adj g⁻¹ x.val.lin :=
  (G.adj_base g⁻¹ x.val.lin).symm

omit [CharP L 2] in
theorem vector_Ad (g : G.Point K) (x : G.lie) :
    localAd (extendPoint L g) (vector L x) = vector L (localAd g x) := by
  apply vector_ext
  intro a
  have h (b : A) : (vector L x).val.lin (1 ⊗ₜ[K] b) =
      ((Algebra.ofId K L).toLinearMap.comp x.val.lin) b := vector_eval L x b
  rw [vector_eval,localAd_lin,localAd_lin,G.restrict_adj L _ h,← extendPoint_inv,
    extendPoint_eq]
  exact LinearMap.congr_fun (G.adj_extend g⁻¹ x.val.lin (Algebra.ofId K L)).symm a

theorem vector_null (red : G.Reductive) (x : Null G) :
    (extendNull red L x).val = vector L x.val :=
  vector_ext L fun a => (extendNull_vector red L x a).trans (vector_eval L x.val a).symm

omit [CharP L 2] in
theorem lieEquiv_tmul (c : L) (x : G.lie) :
    lieEquiv G L (c ⊗ₜ[K] x) = c • vector L x := by
  rw [vector,← map_smul,TensorProduct.smul_tmul',smul_eq_mul,mul_one]

end
end PhaseTwo.KernelField
