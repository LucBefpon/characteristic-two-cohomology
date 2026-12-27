import PhaseTwo.GaloisVectorTensor

/-! # Comparing the two ambient coactions and every linear functional -/

namespace PhaseTwo.GaloisBlock
noncomputable section
open CharTwo
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 560000
variable {K E R I : Type} [Field K] [Field E] [Algebra K E] [CommRing R] [Algebra K R]

namespace Label
open GaloisAction TensorProduct.AlgebraTensorModule
variable (F : IntermediateField K E)
open CharTwo.AffineGroup HeightField
variable {A : Type} [CommRing A] [Algebra K A]

variable {G : AffineGroup K A} (X : G.AlgebraAction R)

theorem rise_coaction_one (x : R) :
    (action E X).ρ (rise F ((1:F) ⊗ₜ[K] x)) =
      tensorEquiv F (cancelBaseChange K F E E R) A ((1:E) ⊗ₜ[F] (action F X).ρ ((1:F) ⊗ₜ[K] x)) := by
  rw [rise_tmul]
  change rho E X ((1:E) ⊗ₜ[K] x) =
    tensorEquiv F (cancelBaseChange K F E E R) A ((1:E) ⊗ₜ[F] rho F X ((1:F) ⊗ₜ[K] x))
  rw [rho_one,rho_one]
  generalize X.ρ x = z
  induction z using TensorProduct.inductionOn with
  | add a b ha hb => simp only [map_add,TensorProduct.tmul_add,ha,hb]
  | tmul r a => rw [Scalar.tensor_tmul,Scalar.tensor_tmul,tensorEquiv_ambient,rise_tmul,rise_tmul]; rfl

theorem rise_coaction (x : F ⊗[K] R) :
    (action E X).ρ (rise F x) =
      tensorEquiv F (cancelBaseChange K F E E R) A ((1:E) ⊗ₜ[F] (action F X).ρ x) := by
  induction x using TensorProduct.inductionOn with
  | add a b ha hb => simp only [map_add,TensorProduct.tmul_add,ha,hb]
  | tmul c x =>
    rw [show c ⊗ₜ[K] x = c • ((1:F) ⊗ₜ[K] x) by rw [TensorProduct.smul_tmul',smul_eq_mul,mul_one],
      map_smul,← IsScalarTower.algebraMap_smul E c (rise _ _),map_smul,rise_coaction_one,
      map_smul,TensorProduct.tmul_smul,← IsScalarTower.algebraMap_smul E c _,map_smul]

def riseDual (u : (G.extendField F).Dual) : (G.extendField E).Dual :=
  Dual.ofLin _ ((LinearMap.liftBaseChange E ((Algebra.linearMap F E).comp u.lin)).comp
    (cancelBaseChange K F E E A).symm.toLinearMap)

theorem riseDual_apply (u : (G.extendField F).Dual) (a : F ⊗[K] A) :
    (riseDual F u).lin (rise F a) = algebraMap F E (u.lin a) := by
  rw [riseDual,Dual.lin_ofLin,rise_apply,LinearMap.comp_apply,LinearEquiv.coe_coe,
    LinearEquiv.symm_apply_apply,LinearMap.liftBaseChange_tmul,one_smul]
  rfl

theorem rise_slice (u : (G.extendField F).Dual) (z : (F ⊗[K] R) ⊗[F] (F ⊗[K] A)) :
    Bar.FiniteGroup.slice (riseDual F u).lin
        (tensorEquiv F (cancelBaseChange K F E E R) A ((1:E) ⊗ₜ[F] z)) =
      rise F (Bar.FiniteGroup.slice u.lin z) := by
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => simp only [TensorProduct.tmul_add,map_add,hx,hy]
  | tmul x a =>
    rw [tensorEquiv_ambient,Bar.FiniteGroup.slice_simple,riseDual_apply,
      Bar.FiniteGroup.slice_simple,map_smul,IsScalarTower.algebraMap_smul]

theorem rise_action (u : (G.extendField F).Dual) (z : F ⊗[K] R) :
    (action E X).rep.action (riseDual F u) (rise F z) =
      rise F ((action F X).rep.action u z) := by
  change Bar.FiniteGroup.slice (riseDual F u).lin ((action E X).ρ (rise F z)) =
    rise F (Bar.FiniteGroup.slice u.lin ((action F X).ρ z))
  rw [rise_coaction,rise_slice]

end Label
end
end PhaseTwo.GaloisBlock
