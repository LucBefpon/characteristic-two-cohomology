import PhaseTwo.GaloisVectorTensor

/-! # The coefficient formula for restriction of scalars -/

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
variable {A : Type} [CommRing A] [Algebra K A] {G : AffineGroup K A}

variable {M : Type} [AddCommGroup M] [Module K M] [Module F M] [IsScalarTower K F M]

theorem cancel_slice (u : G.Dual) (z : M ⊗[F] (F ⊗[K] A)) :
    Bar.FiniteGroup.slice u.lin (cancelBaseChange K F F M A z) =
      Bar.FiniteGroup.slice (upperDual F u).lin z := by
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add,hx,hy]
  | tmul x y =>
    induction y using TensorProduct.inductionOn with
    | add y z hy hz => simp only [TensorProduct.tmul_add,map_add,hy,hz]
    | tmul c a =>
      rw [cancelBaseChange_tmul,Bar.FiniteGroup.slice_simple,Bar.FiniteGroup.slice_simple,
        upperDual,Dual.lin_ofLin,LinearMap.liftBaseChange_tmul]
      change u.lin a • (c • x) = (c * algebraMap K F (u.lin a)) • x
      rw [mul_comm,mul_smul,IsScalarTower.algebraMap_smul]

/-- The coaction over K is forced by the action of the lifted K-linear functionals. -/
theorem restrict_iff (V : (G.extendField F).Representation M) (U : G.Representation M) :
    (∀ x, U.coact x = cancelBaseChange K F F M A (V.coact x)) ↔
      ∀ (u : G.Dual) (x : M), U.action u x = V.action (upperDual F u) x := by
  constructor
  · intro h u x
    rw [Bar.FiniteGroup.Comodule.action_apply,h,cancel_slice]
    rfl
  intro h x
  apply Bar.FiniteGroup.slice_ext_right
  intro u
  change Bar.FiniteGroup.slice (Dual.ofLin G u).lin _ =
    Bar.FiniteGroup.slice (Dual.ofLin G u).lin _
  rw [cancel_slice]
  exact h (Dual.ofLin G u) x

end Label
end
end PhaseTwo.GaloisBlock
