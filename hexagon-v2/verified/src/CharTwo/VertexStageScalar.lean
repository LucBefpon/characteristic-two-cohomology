import CharTwo.VertexStageTower
import CharTwo.SymbolAdjunctionTensor

/-!
# Rational semilinearity on the ordinary Ext groups

The R-module structure is a morphism of rational representations when
the tensor product has the diagonal G-action.
-/
namespace CharTwo.Canonical.Stage.Tower
noncomputable section
open Direct AffineGroup
open scoped TensorProduct
set_option autoImplicit false
variable {K R A : Type} [Field K] [CommRing R] [Algebra K R] [CommRing A] [Algebra K A]
    {G : AffineGroup K A} {U : IndexedAlgebra K R ℤ} {X : G.AlgebraAction R}
    {h : Graded U X} (Y : Tower h) (hd : G.separating)

def scalar (U : IndexedAlgebra K R ℤ) (m n : ℕ) :
    R ⊗[K] All U m n →ₗ[K] All U m n :=
  TensorProduct.lift (Algebra.lsmul K (A := R) K (All U m n)).toLinearMap

theorem scalar_apply (m n : ℕ) (a : R) (x : All U m n) :
    scalar U m n (a ⊗ₜ[K] x) = a • x := rfl

theorem semilinear (m n : ℕ) :
    Representation.TestMap (X.rep.tensor (Y.ordinary m n) hd) (Y.ordinary m n) (scalar U m n) := by
  apply test hd
  intro g t
  induction t using TensorProduct.inductionOn with
  | add u v hu hv => simp only [map_add,hu,hv]
  | tmul a x =>
    rw [Representation.tensor_points,Y.ordinary_point,Y.ordinary_point,X.act_rep,
      scalar_apply,scalar_apply,allAct_smul]

end
end CharTwo.Canonical.Stage.Tower
