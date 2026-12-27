import PhaseTwo.RootVectorWeight

/-! # Rational slices preserve geometric Lie weight spaces -/

namespace PhaseTwo.RootVector
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.AlgebraAction
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 600000
open CharTwo.Lattice
open KernelField
variable {K L A : Type} [Field K] [Field L] [Algebra K L] [CharP K 2] [CharP L 2]
    [IsAlgClosed L] [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
    {G : AffineGroup K A} {F : (G.extendField L).Flag}
    {σ : (splitTorus K F.rank).Hom G}
    (hs : ∀ t, (σ.scalarExtension L).point (UpperField.parameter K t) = F.T.τ t)
    {a : F.P} {v : (G.extendField L).lie}

include hs

omit [CharP K 2] [Algebra.FiniteType K A] in
theorem projection (d : F.Data) (a : F.P) (x : A) :
    (d.split (G.extendField L).conjugation.rep).proj a ((1:L) ⊗ₜ[K] x) =
      1 ⊗ₜ[K] NormalSplit.project σ G.conjugation a x := by
  let h := Scalar.Extends.original K L A
  have he (z : A) : h.equiv ((1:L) ⊗ₜ[K] z) = 1 ⊗ₜ[K] z := h.equiv_one z
  have ht := NormalSplit.project_eq h (G.scalar_conjugation L) hs d a ((1:L) ⊗ₜ[K] x)
  apply h.equiv.symm.injective
  rw [← ht,← he x,AlgEquiv.symm_apply_apply,LinearMap.baseChange_tmul,
    ← he (NormalSplit.project _ _ _ _),AlgEquiv.symm_apply_apply,he]

theorem slice_weight (d : F.Data) (hv : F.T.Weight a v) (p : L →ₗ[K] K) :
    F.T.Weight a (vector L (HeightConjugate.slice p v)) := by
  apply of_projected d
  intro x
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add,map_add,hx,hy,map_add]
  | tmul c x =>
    rw [← Scalar.smul_one,map_smul,map_smul,map_smul,projection hs,vector_eval,vector_eval,
      HeightConjugate.slice_eval,HeightConjugate.slice_eval,← projection hs d,projected d hv]
end
end PhaseTwo.RootVector
