import PhaseTwo.ManuscriptEarlyStabilizerExpansion

/-! # The left adjoint action on test algebras and its coefficient maps -/

namespace PhaseTwo.Manuscript.Stabilizer
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Lattice
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {K A R : Type} [Field K] [CommRing A] [Algebra K A] [CommRing R] [Algebra K R]
    {G : AffineGroup K A} {F : G.Flag} {d : F.Data}

theorem conv_scaleL (u v : A →ₗ[K] R) (q : R) :
    G.conv (q • u) v = q • G.conv u v := by
  ext a
  rw [LinearMap.smul_apply,conv_apply,conv_apply]
  generalize G.Δ a = t
  induction t using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add,hx,hy,map_add,smul_add]
  | tmul x y => rw [pair_tmul,pair_tmul,LinearMap.smul_apply,smul_mul_assoc]

theorem conv_scaleR (u v : A →ₗ[K] R) (q : R) :
    G.conv u (q • v) = q • G.conv u v := by
  ext a
  rw [LinearMap.smul_apply,conv_apply,conv_apply]
  generalize G.Δ a = t
  induction t using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add,hx,hy,map_add,smul_add]
  | tmul x y => rw [pair_tmul,pair_tmul,LinearMap.smul_apply,mul_smul_comm]

def action (x : G.Point R) : (A →ₗ[K] R) →ₗ[R] (A →ₗ[K] R) where
  toFun := G.adj x⁻¹
  map_add' u v := by rw [adj,adj,adj,conv_add_right,conv_add_left]
  map_smul' q v := by rw [adj,adj,conv_scaleR,conv_scaleL]; rfl

theorem action_mul (x y : G.Point R) (v : A →ₗ[K] R) :
    action (x*y) v = action x (action y v) := by
  change G.adj (x*y)⁻¹ v = _
  rw [mul_inv_rev,adj_mul]
  rfl

theorem action_one (v : A →ₗ[K] R) : action (1 : G.Point R) v = v := by
  change G.adj (1 : G.Point R)⁻¹ v = _
  rw [inv_one,adj_one]

theorem action_field (x : G.Point K) (v : G.lie) :
    action x (G.scalarLie K v) = G.scalarLie K (localAd x v) := by
  change G.adj (base K x⁻¹) (G.scalarLie K v) = _
  rw [adj_base]
  rfl

theorem action_extend {S : Type} [CommRing S] [Algebra K S] (φ : R →ₐ[K] S)
    (x : G.Point R) (v : G.lie) (a : A) :
    φ (action x (G.scalarLie R v) a) = action (Point.extend φ x) (G.scalarLie S v) a := by
  have he : φ.toLinearMap.comp (G.scalarLie R v) = G.scalarLie S v := by
    ext b
    exact φ.commutes (v.val.lin b)
  have h := G.adj_extend x⁻¹ (G.scalarLie R v) φ
  rw [he,map_inv] at h
  exact DFunLike.congr_fun h a

theorem scalar_eval (v : G.lie) (a : A) :
    G.scalarLie R v a = algebraMap K R (v.val.lin a) := rfl

def scalar (R : Type) [CommRing R] [Algebra K R] :
    G.lie →ₗ[K] (A →ₗ[K] R) where
  toFun := G.scalarLie R
  map_add' u v := by ext a; rw [LinearMap.add_apply,scalar_eval,scalar_eval,scalar_eval,
    Submodule.coe_add,Dual.lin_add,LinearMap.add_apply,map_add]
  map_smul' q v := by
    ext a
    change algebraMap K R (q * v.val.lin a) = q • algebraMap K R (v.val.lin a)
    rw [map_mul,Algebra.smul_def]

end
end PhaseTwo.Manuscript.Stabilizer
