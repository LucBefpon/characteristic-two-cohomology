import PhaseTwo.KernelFieldTest

/-! # Tangent vectors with values in arbitrary test algebras and extension of the ground field -/
namespace PhaseTwo.KernelField
noncomputable section
open CharTwo CharTwo.AffineGroup
open CharTwo.AstraSprint.Lines CharTwo.Extension.Integration
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 760000

variable {K A L R S : Type} [Field K] [CommRing A] [Algebra K A] {G : AffineGroup K A}
    [Field L] [Algebra K L] [CommRing R] [Algebra K R]
    [CommRing S] [Algebra L S] [Algebra K S] [IsScalarTower K L S]
    (i : R →ₐ[K] S)

variable (L)
def liftVector (v : A →ₗ[K] R) : L ⊗[K] A →ₗ[L] S :=
  LinearMap.liftBaseChange L (i.toLinearMap.comp v)

theorem liftVector_apply (v : A →ₗ[K] R) (a : A) :
    liftVector (L := L) i v (1 ⊗ₜ[K] a) = (i.toLinearMap.comp v) a := by
  rw [liftVector,LinearMap.liftBaseChange_tmul,one_smul]

theorem liftVector_derives {v : A →ₗ[K] R} (hv : DerivesAt (1 : G.Point R) v) :
    DerivesAt (1 : (G.extendField L).Point S) (liftVector (L := L) i v) := by
  intro x y
  induction x using TensorProduct.inductionOn with
  | add a b ha hb => rw [add_mul,map_add,ha,hb,map_add,map_add,add_mul,mul_add,add_add_add_comm]
  | tmul c a =>
    induction y using TensorProduct.inductionOn with
    | add z w hz hw => rw [mul_add,map_add,hz,hw,map_add,map_add,mul_add,add_mul,add_add_add_comm]
    | tmul d b =>
      simp only [Algebra.TensorProduct.tmul_mul_tmul,liftVector,LinearMap.liftBaseChange_tmul,
        LinearMap.comp_apply,AlgHom.toLinearMap_apply,Point.one_eval,G.extendField_ε_tmul,hv a b,
        Algebra.smul_def,map_add,map_mul,AlgHom.commutes,IsScalarTower.algebraMap_apply K L S]
      ring

theorem liftVector_conv (u v : A →ₗ[K] R) (a : A) :
    (G.extendField L).conv (liftVector (L := L) i u) (liftVector (L := L) i v)
      (1 ⊗ₜ[K] a) = i (G.conv u v a) := by
  rw [G.restrict_conv L (liftVector_apply L i u) (liftVector_apply L i v),← G.conv_extend]
  rfl

variable [CharP K 2] [Algebra.FiniteType K A]
theorem scalar_vector (x : G.lie) (a : A) :
    (G.extendField L).scalarLie S (vector L x) (1 ⊗ₜ[K] a) =
      (i.toLinearMap.comp (G.scalarLie R x)) a := by
  change algebraMap L S ((vector L x).val.lin (1 ⊗ₜ[K] a)) = i (algebraMap K R (x.val.lin a))
  rw [vector_eval,AlgHom.commutes,IsScalarTower.algebraMap_apply K L S]

theorem liftVector_commutes {x : G.lie} {v : A →ₗ[K] R} (hv : DLine.CommutesWith x v) :
    DLine.CommutesWith (vector L x) (liftVector (L := L) i v) := by
  apply LinearMap.ext
  intro z
  change (_ + _ : L ⊗[K] A →ₗ[L] S) z = (0 : L ⊗[K] A →ₗ[L] S) z
  induction z using TensorProduct.inductionOn with
  | add a b ha hb => rw [map_add,ha,hb,map_add]
  | tmul c a =>
    rw [← Scalar.smul_one,map_smul,map_smul]
    apply congrArg (c • ·)
    rw [LinearMap.add_apply,G.restrict_conv L (scalar_vector L i x) (liftVector_apply L i v),
      G.restrict_conv L (liftVector_apply L i v) (scalar_vector L i x),← G.conv_extend,← G.conv_extend]
    have e := congrArg i (LinearMap.congr_fun hv a)
    rw [LinearMap.add_apply,map_add,LinearMap.zero_apply,map_zero] at e
    exact e

end
end PhaseTwo.KernelField
