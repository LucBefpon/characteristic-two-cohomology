import CharTwo.SymbolAdjunctionRegular
import PhaseTwo.UpperFieldWeight

/-! # Extracting a rational coefficient of a linear representation over the ground field -/

namespace PhaseTwo.GroundFiltration
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.Lattice
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 540000
variable {K A B M L : Type} [Field K] [CommRing A] [Algebra K A]
    [CommRing B] [Algebra K B] [AddCommGroup M] [Module K M]
    {G : AffineGroup K A} {H : AffineGroup K B} [Field L] [Algebra K L]
    (V : G.Representation M) (σ : H.Hom G) (u : M →ₗ[K] K)


open Representation

theorem scalar_slice (x : L ⊗[K] M) :
    scalar L u x = CharTwo.slice u (TensorProduct.comm K L M x) := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add,map_add,hx,hy,map_add]
  | tmul c x => rw [scalar_tmul,TensorProduct.comm_tmul,CharTwo.slice_tmul]

theorem scalar_ext {x y : L ⊗[K] M} (h : ∀ u : M →ₗ[K] K, scalar L u x = scalar L u y) :
    x = y := by
  apply (TensorProduct.comm K L M).injective
  apply CharTwo.slice_ext
  exact fun u => by rw [← scalar_slice,← scalar_slice,h]

def pulled : M →ₗ[K] B := σ.pull.toLinearMap.comp (V.coeff u)

theorem pulled_point (g : (H.extendField L).Point L) (x : L ⊗[K] M) :
    g.eval ((pulled V σ u).baseChange L x) =
      scalar L u (V.onTest L (σ.point (H.restrictPoint L L g)) x) := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add,map_add,hx,hy,map_add,map_add]
  | tmul c x =>
    rw [LinearMap.baseChange_tmul,← Scalar.smul_one,map_smul]
    change c • (σ.point (H.restrictPoint L L g)).eval (V.coeff u x) = _
    rw [V.coeff_test,Representation.onTest_tmul,one_smul,Representation.onTest_tmul,map_smul]

def operator (v : B →ₗ[K] K) : M →ₗ[K] M :=
  V.action (Dual.ofLin G (v.comp σ.pull.toLinearMap))

theorem operator_apply (v : B →ₗ[K] K) (x : M) :
    u (operator V σ v x) = v (pulled V σ u x) :=
  (V.coeff_eval u (Dual.ofLin G (v.comp σ.pull.toLinearMap)) x).symm

theorem operator_scalar (v : B →ₗ[K] K) (x : L ⊗[K] M) :
    scalar L u ((operator V σ v).baseChange L x) =
      scalar L v ((pulled V σ u).baseChange L x) := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add,map_add,hx,hy,map_add,map_add]
  | tmul c x =>
    rw [LinearMap.baseChange_tmul,LinearMap.baseChange_tmul,scalar_tmul,scalar_tmul,operator_apply]

end
end PhaseTwo.GroundFiltration
