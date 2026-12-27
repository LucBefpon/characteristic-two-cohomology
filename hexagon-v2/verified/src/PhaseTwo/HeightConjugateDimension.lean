import PhaseTwo.HeightConjugateScalar

/-! # Lie dimension and extension of scalars for affine groups -/

noncomputable section
namespace PhaseTwo.HeightConjugate
open CharTwo CharTwo.AffineGroup CharTwo.Lattice
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {K A : Type} [Field K] [CommRing A] [Algebra K A] {G : AffineGroup K A}
    {r : ℕ} {T : G.Torus r} {F : G.Flag} {d : F.Data}
    {L : Type} [Field L] [Algebra K L]


def restrictLie (G : AffineGroup K A) (L : Type) [Field L] [Algebra K L] :
    (G.extendField L).lie →ₗ[L] G.tangentVectors L where
  toFun v := ⟨(v.val.lin.restrictScalars K).comp
    (Algebra.TensorProduct.includeRight (R := K) (A := L) (B := A)).toLinearMap,by
      intro a b
      change v.val.lin (Scalar.incl K L A (a*b)) =
        (1 : G.Point L).eval a * v.val.lin (Scalar.incl K L A b) +
        (1 : G.Point L).eval b * v.val.lin (Scalar.incl K L A a)
      rw [map_mul,v.property,Scalar.incl_apply,Scalar.incl_apply,G.extendField_ε,G.extendField_ε,
        Point.one_eval,Point.one_eval]⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem restrictLie_eval (v : (G.extendField L).lie) (a : A) :
    (restrictLie G L v).val a = v.val.lin ((1 : L) ⊗ₜ[K] a) := rfl

theorem extend_derivation (v : G.tangentVectors L) :
    (Dual.ofLin (G.extendField L) (LinearMap.liftBaseChange L v.val)).Primitive := by
  intro x y
  rw [Dual.lin_ofLin]
  induction x using TensorProduct.inductionOn with
  | add a b ha hb => rw [add_mul,map_add,ha,hb,map_add,map_add,add_mul,mul_add,add_add_add_comm]
  | tmul c a =>
    induction y using TensorProduct.inductionOn with
    | add z w hz hw => rw [mul_add,map_add,hz,hw,map_add,map_add,mul_add,add_mul,add_add_add_comm]
    | tmul e b =>
      rw [Algebra.TensorProduct.tmul_mul_tmul,LinearMap.liftBaseChange_tmul,
        LinearMap.liftBaseChange_tmul,LinearMap.liftBaseChange_tmul,
        G.extendField_ε_tmul,G.extendField_ε_tmul,v.property,Point.one_eval,Point.one_eval]
      simp only [smul_eq_mul]
      ring

theorem restrictLie_bijective (G : AffineGroup K A) (L : Type) [Field L] [Algebra K L] :
    Function.Bijective (restrictLie G L) := by
  constructor
  · intro x y h
    apply Subtype.ext
    apply Dual.ext
    intro a
    induction a using TensorProduct.inductionOn with
    | add a b ha hb => rw [map_add,map_add,ha,hb]
    | tmul c a =>
      rw [← Scalar.smul_one,map_smul,map_smul,← restrictLie_eval,← restrictLie_eval,h]
  intro v
  refine ⟨⟨_,extend_derivation v⟩,Subtype.ext (LinearMap.ext fun a => ?_)⟩
  rw [restrictLie_eval,Dual.lin_ofLin,LinearMap.liftBaseChange_tmul,one_smul]

theorem lie_dimension [CharP K 2] [Algebra.FiniteType K A]
    (G : AffineGroup K A) (L : Type) [Field L] [Algebra K L] :
    Module.finrank L (G.extendField L).lie = Module.finrank K G.lie := by
  let e := LinearEquiv.ofBijective (restrictLie G L) (restrictLie_bijective G L)
  exact (e.trans (G.tangentBaseChange L).symm).finrank_eq.trans Module.finrank_baseChange

end PhaseTwo.HeightConjugate
end
