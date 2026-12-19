import CharTwo.SymbolAdjunctionCoefficient

/-!
# Frobenius reciprocity for the left regular module

An equivariant map to the regular functions is determined by its
evaluation at one. Testing the inverse formula at the universal point
works without density of base-field points.
-/
namespace CharTwo.AffineGroup.Representation
open scoped TensorProduct
open Algebra.TensorProduct
noncomputable section
set_option autoImplicit false
variable {K A M S : Type} [Field K] [CommRing A] [Algebra K A]
    [CommRing S] [Algebra K S] [AddCommGroup M] [Module K M]
    {G : AffineGroup K A} (V : G.Representation M)

theorem tensor_evaluate (G : AffineGroup K A) (p : M →ₗ[K] A) (t : M ⊗[K] A) :
    TensorProduct.map p LinearMap.id t =
      LinearMap.liftBaseChange (A ⊗[K] A) (G.leftPoint (AlgHom.id K A)).eval.toLinearMap
        (p.baseChange (A ⊗[K] A) (specialize (G.input A).eval.toLinearMap t)) := by
  induction t using TensorProduct.inductionOn with
  | add t s ht hs => rw [map_add,map_add,map_add,map_add,ht,hs]
  | tmul m a =>
    rw [TensorProduct.map_tmul,specialize_tmul,LinearMap.baseChange_tmul,
      LinearMap.liftBaseChange_tmul]
    change p m ⊗ₜ[K] a = ((1 : A) ⊗ₜ[K] a) * (p m ⊗ₜ[K] (1 : A))
    rw [tmul_mul_tmul,one_mul,mul_one]

theorem inverseCoeff_left (l : M →ₗ[K] K) :
    V.Intertwines G.leftRegular.rep (V.inverseCoeff l) := by
  intro m
  rw [tensor_evaluate G]
  have e : specialize (G.input A).eval.toLinearMap (V.coact m) =
      V.onTest _ (G.input A) (1 ⊗ₜ[K] m) := by rw [onTest_tmul,one_smul]
  rw [e,inverseCoeff_test]
  change ((G.input A)⁻¹ * G.leftPoint (AlgHom.id K A)).eval (G.σ (V.coeff l m)) = _
  rw [←Point.inv_eval,coeff_test,mul_inv_rev,inv_inv,map_mul,mul_apply_eq_comp]

theorem eval_one_test (p : M →ₗ[K] A) (x : S ⊗[K] M) :
    scalar S (G.ε.toLinearMap.comp p) x =
      LinearMap.liftBaseChange S (1 : G.Point S).eval.toLinearMap (p.baseChange S x) := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add,map_add,map_add,hx,hy]
  | tmul s x =>
    rw [scalar_tmul,LinearMap.comp_apply,LinearMap.baseChange_tmul,
      LinearMap.liftBaseChange_tmul,AlgHom.toLinearMap_apply,AlgHom.toLinearMap_apply,
      Point.one_eval,Algebra.smul_def,smul_eq_mul,mul_comm]

theorem regular_test (p : V.homSpace G.leftRegular.rep) (g : G.Point S) (x : S ⊗[K] M) :
    scalar S (G.ε.toLinearMap.comp p.val) (V.onTest S g x) =
      LinearMap.liftBaseChange S g⁻¹.eval.toLinearMap (p.val.baseChange S x) := by
  rw [eval_one_test,←HomSpace.test,G.leftRegular.testValue,G.leftRegular_point,mul_one]

theorem inverseCoeff_eval (p : V.homSpace G.leftRegular.rep) :
    V.inverseCoeff (G.ε.toLinearMap.comp p.val) = p.val := by
  apply LinearMap.ext
  intro m
  have e := V.regular_test p G.generic⁻¹ (1 ⊗ₜ[K] m)
  rw [inv_inv,LinearMap.baseChange_tmul,LinearMap.liftBaseChange_tmul,one_smul,←coeff_test] at e
  exact e

theorem eval_inverseCoeff (l : M →ₗ[K] K) (m : M) :
    G.ε (V.inverseCoeff l m) = l m := by
  have e := V.inverseCoeff_ground l 1 m
  rwa [Point.one_eval,Algebra.algebraMap_self_apply,inv_one,map_one,one_apply_eq_self] at e

def regularEquiv : V.homSpace G.leftRegular.rep ≃ₗ[K] (M →ₗ[K] K) where
  toFun p := G.ε.toLinearMap.comp p.val
  invFun l := ⟨V.inverseCoeff l,V.inverseCoeff_left l⟩
  left_inv p := Subtype.ext (V.inverseCoeff_eval p)
  right_inv l := LinearMap.ext (V.eval_inverseCoeff l)
  map_add' p q := LinearMap.ext fun m => map_add G.ε.toLinearMap (p.val m) (q.val m)
  map_smul' c p := LinearMap.ext fun m => map_smul G.ε.toLinearMap c (p.val m)

end
end CharTwo.AffineGroup.Representation
