import CharTwo.VertexStageAlgebra

/-!
# Explicit semilinearity of ordinary Ext on scheme points

This evaluates the diagram's rational scalar map on arbitrary vectors
and arbitrary scalars over the test algebra.
-/
namespace CharTwo.Canonical.Stage
noncomputable section
open AffineGroup
open scoped TensorProduct
set_option autoImplicit false
variable {K R A S M : Type} [Field K] [CommRing R] [Algebra K R]
    [CommRing A] [Algebra K A] {G : AffineGroup K A} [CommRing S] [Algebra K S]
    [AddCommGroup M] [Module K M] [Module R M] [IsScalarTower K R M]

def scalarMap (K R M : Type) [Field K] [CommRing R] [Algebra K R]
    [AddCommGroup M] [Module K M] [Module R M] [IsScalarTower K R M] :
    R ⊗[K] M →ₗ[K] M :=
  TensorProduct.lift (Algebra.lsmul K (A := R) K M).toLinearMap

theorem specialize_scalar (g : G.Point S) (u : R ⊗[K] A) (v : M ⊗[K] A) :
    Representation.specialize g.eval.toLinearMap (TensorProduct.map (scalarMap K R M)
      LinearMap.id (Representation.pairTensor (u ⊗ₜ[K] v))) =
    extendedScalar K R S M (Representation.specialize g.eval.toLinearMap u)
      (Representation.specialize g.eval.toLinearMap v) := by
  induction u using TensorProduct.inductionOn with
  | add a b ha hb => simp only [TensorProduct.add_tmul,map_add,LinearMap.add_apply,ha,hb]
  | tmul a b =>
    induction v using TensorProduct.inductionOn with
    | add c d hc hd => simp only [TensorProduct.tmul_add,map_add,hc,hd]
    | tmul x y =>
      change g.eval (b*y) ⊗ₜ[K] (a • x) =
        extendedScalar K R S M (g.eval b ⊗ₜ[K] a) (g.eval y ⊗ₜ[K] x)
      rw [map_mul,extendedScalar_tmul]

theorem semilinear_test (X : G.AlgebraAction R) (V : G.Representation M)
    (hd : G.separating) (h : (X.rep.tensor V hd).TestMap V (scalarMap K R M))
    (g : G.Point S) (r : S ⊗[K] R) (v : S ⊗[K] M) :
    V.onTest S g (extendedScalar K R S M r v) =
      extendedScalar K R S M (X.rep.onTest S g r) (V.onTest S g v) := by
  have hco (a : R) (x : M) :
      Representation.specialize g.eval.toLinearMap (V.coact (a • x)) =
        extendedScalar K R S M (Representation.specialize g.eval.toLinearMap (X.rep.coact a))
          (Representation.specialize g.eval.toLinearMap (V.coact x)) :=
    (congrArg (Representation.specialize g.eval.toLinearMap)
      ((Representation.intertwines_test _ _ _).mpr h (a ⊗ₜ[K] x))).trans
      (specialize_scalar g (X.rep.coact a) (V.coact x))
  induction r using TensorProduct.inductionOn with
  | add a b ha hb => simp only [map_add,LinearMap.add_apply,ha,hb]
  | tmul s a =>
    induction v using TensorProduct.inductionOn with
    | add c d hc hd => simp only [map_add,hc,hd]
    | tmul t x =>
      rw [extendedScalar_tmul,Representation.onTest_tmul,Representation.onTest_tmul,
        Representation.onTest_tmul,hco,map_smul,map_smul,LinearMap.smul_apply,mul_smul,smul_comm]

namespace Tower
open Direct
variable {U : IndexedAlgebra K R ℤ} {X : G.AlgebraAction R}
    {h : Graded U X} (Y : Tower h) (hd : G.separating)

include hd in
theorem scalar_test (m n : ℕ) (S : Type) [CommRing S] [Algebra K S] (g : G.Point S)
    (r : S ⊗[K] R) (v : S ⊗[K] All U m n) :
    (Y.ordinary m n).onTest S g (extendedScalar K R S (All U m n) r v) =
      extendedScalar K R S (All U m n) (X.rep.onTest S g r) ((Y.ordinary m n).onTest S g v) :=
  semilinear_test X (Y.ordinary m n) hd (Y.semilinear hd m n) g r v

end Tower
end
end CharTwo.Canonical.Stage
