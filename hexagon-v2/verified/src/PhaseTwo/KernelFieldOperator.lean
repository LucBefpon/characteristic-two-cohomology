import PhaseTwo.KernelFieldLie
import PhaseTwo.RepKernel

/-! # The infinitesimal kernels after arbitrary extension of fields -/
namespace PhaseTwo.KernelField
noncomputable section
open CharTwo CharTwo.AffineGroup
open CharTwo.AstraSprint.Lines CharTwo.Extension.Integration
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 760000

open HeightConjugate LineField CharTwo.Extension.OrbitGeometry
open CharTwo.AstraSprint.TheoremD
variable {K A : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] {G : AffineGroup K A}
    (L : Type) [Field L] [Algebra K L] [CharP L 2]

theorem ad_tmul (x : G.lie) (c : L) (v : G.lie) :
    (G.extendField L).model.ad (vector L x) (lieEquiv G L (c ⊗ₜ[K] v)) =
      lieEquiv G L (c ⊗ₜ[K] (G.model.ad x v)) := by
  rw [lieEquiv_tmul,lieEquiv_tmul,map_smul,vector_ad]

omit [CharP L 2] in
theorem Ad_tmul (y : G.Point K) (c : L) (v : G.lie) :
    localAd (extendPoint L y) (lieEquiv G L (c ⊗ₜ[K] v)) =
      lieEquiv G L (c ⊗ₜ[K] (localAd y v)) := by
  rw [lieEquiv_tmul,lieEquiv_tmul,map_smul,vector_Ad]

omit [CharP L 2] in
theorem diff_tmul (y : G.Point K) (c : L) (v : G.lie) :
    diffOp (extendPoint L y) (lieEquiv G L (c ⊗ₜ[K] v)) =
      lieEquiv G L (c ⊗ₜ[K] (diffOp y v)) := by
  rw [diffOp_apply,diffOp_apply,TensorProduct.tmul_add,map_add,Ad_tmul]

theorem ad_kernel (x : G.lie) :
    ((G.model.ad x).ker.baseChange L).map (lieEquiv G L).toLinearMap =
      ((G.extendField L).model.ad (vector L x)).ker :=
  ABDimension.kernel_commutes _ _ _ (lieEquiv G L) (ad_tmul L x)

omit [CharP L 2] in
theorem Ad_kernel (y : G.Point K) :
    ((diffOp y).ker.baseChange L).map (lieEquiv G L).toLinearMap =
      (diffOp (extendPoint L y)).ker :=
  ABDimension.kernel_commutes _ _ _ (lieEquiv G L) (diff_tmul L y)

theorem ad_dimension (x : G.lie) :
    Module.finrank L ((G.extendField L).model.ad (vector L x)).ker =
      Module.finrank K (G.model.ad x).ker :=
  (ABDimension.finrank_scalar
    (ABDimension.restrict_base _ _ _ (ad_kernel L x))).symm

omit [CharP L 2] in
theorem Ad_dimension (y : G.Point K) :
    Module.finrank L (diffOp (extendPoint L y)).ker =
      Module.finrank K (diffOp y).ker :=
  (ABDimension.finrank_scalar
    (ABDimension.restrict_base _ _ _ (Ad_kernel L y))).symm

theorem operator_iff (x : G.lie) (y : G.Point K) :
    ((G.extendField L).model.ad (vector L x)).ker ≤ (diffOp (extendPoint L y)).ker ↔
      (G.model.ad x).ker ≤ (diffOp y).ker := by
  constructor
  · intro h v hv
    apply (Rep.mem_diff_kernel _ _).mpr
    apply vector_injective L
    rw [← vector_Ad]
    apply (Rep.mem_diff_kernel _ _).mp
    apply h
    rw [LinearMap.mem_ker,vector_ad,LinearMap.mem_ker.mp hv]
    rw [vector,TensorProduct.tmul_zero,map_zero]
  intro h
  rw [← ad_kernel,← Ad_kernel]
  exact Submodule.map_mono (Submodule.baseChange_mono L h)

end
end PhaseTwo.KernelField
