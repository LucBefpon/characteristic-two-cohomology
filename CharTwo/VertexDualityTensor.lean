import CharTwo.VertexDualityExterior
import CharTwo.VertexSchemeBase

/-!
# Transformation of top exterior powers

On the free module P ⊗ V use the coefficient action on P and the
variable action on V. The induced action on the representing top
exterior module is the determinant times the coefficient action.
-/
namespace CharTwo.Canonical.Ambient
noncomputable section
open AffineGroup
open scoped TensorProduct
set_option autoImplicit false
variable {K P A M ι : Type} [Field K] [CommRing P] [Algebra K P]
    [CommRing A] [Algebra K A] {G : AffineGroup K A} {X : G.AlgebraAction P}
    [AddCommGroup M] [Module K M] (V : G.Representation M) (g : G.Point K)

def coefficients (X : G.AlgebraAction P) (g : G.Point K) : Module.End K (P ⊗[K] M) :=
  TensorProduct.map (X.act g).toLinearMap LinearMap.id

theorem coefficients_tmul (a : P) (m : M) :
    coefficients X g (a ⊗ₜ[K] m) = X.act g a ⊗ₜ[K] m := rfl

def tensorAction (X : G.AlgebraAction P) (V : G.Representation M) (g : G.Point K) :
    Module.End K (P ⊗[K] M) :=
  ((V.onTest P (base P g)).restrictScalars K).comp (coefficients X g)

theorem tensorAction_tmul (a : P) (m : M) :
    tensorAction X V g (a ⊗ₜ[K] m) = X.act g a ⊗ₜ[K] V.onPoints g m :=
  V.onTest_base g (X.act g a) m

theorem tensorAction_smul (a : P) (x : P ⊗[K] M) :
    tensorAction X V g (a • x) = X.act g a • tensorAction X V g x := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => rw [smul_add,map_add,hx,hy,map_add,smul_add]
  | tmul b m =>
    rw [TensorProduct.smul_tmul',tensorAction_tmul,tensorAction_tmul,TensorProduct.smul_tmul',
      smul_eq_mul,smul_eq_mul,map_mul]

variable (b : Module.Basis ι K M)

theorem coefficients_repr (x : P ⊗[K] M) (i : ι) :
    (b.baseChange P).repr (coefficients X g x) i =
      X.act g ((b.baseChange P).repr x i) := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add,Finsupp.add_apply,hx,hy]
  | tmul a m =>
    rw [coefficients_tmul,Module.Basis.baseChange_repr_tmul,Module.Basis.baseChange_repr_tmul,
      map_smul]

variable [Fintype ι] [DecidableEq ι]

theorem coefficients_det (v : ι → P ⊗[K] M) :
    (b.baseChange P).det (coefficients X g ∘ v) = X.act g ((b.baseChange P).det v) := by
  rw [Module.Basis.det_apply,Module.Basis.det_apply,AlgHom.map_det]
  apply congrArg Matrix.det
  apply Matrix.ext
  intro i j
  rw [AlgHom.mapMatrix_apply,Matrix.map_apply,Module.Basis.toMatrix_apply,
    Module.Basis.toMatrix_apply,Function.comp_apply,coefficients_repr]

theorem tensorAction_det (v : ι → P ⊗[K] M) :
    (b.baseChange P).det (tensorAction X V g ∘ v) =
      LinearMap.det (V.onTest P (base P g)) * X.act g ((b.baseChange P).det v) := by
  rw [←coefficients_det g b v,←Module.Basis.det_comp]
  rfl

end
end CharTwo.Canonical.Ambient
