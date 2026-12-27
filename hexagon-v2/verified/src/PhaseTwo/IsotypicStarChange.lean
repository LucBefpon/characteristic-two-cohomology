import PhaseTwo.IsotypicChange

/-! # Specialization of a change of representation to geometric test points -/
namespace PhaseTwo.IsotypicStar
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag.Data CharTwo.Lattice
open scoped TensorProduct Classical
set_option autoImplicit false
set_option maxHeartbeats 700000

open TensorProduct.AlgebraTensorModule Isotypic HeightField
variable {E B N : Type} [Field E] [CommRing B] [Algebra E B] [AddCommGroup N] [Module E N]
    {J : AffineGroup E B} {W : J.Representation N}
variable {K A M : Type} [Field K] [Algebra K E] [CommRing A] [Algebra K A]
    [AddCommGroup M] [Module K M] {H : AffineGroup K A} {V : H.Representation M}
    {j : J.Isomorphism (H.extendField E)}
    (p : Change j V W)
variable {L : Type} [Field L] [Algebra K L] [Algebra E L] [IsScalarTower K E L]


def layerIso (L : Type) [Field L] [Algebra K L] [Algebra E L] [IsScalarTower K E L] :
    L ⊗[K] M ≃ₗ[L] L ⊗[E] N :=
  (cancelBaseChange K E L L M).symm.trans (LinearEquiv.baseChange E L _ _ p.e)

theorem layerIso_tmul (z : L) (x : M) :
    layerIso p L (z ⊗ₜ[K] x) = z ⊗ₜ[E] p.e ((1:E) ⊗ₜ[K] x) := by
  rw [layerIso,LinearEquiv.trans_apply,cancelBaseChange_symm_tmul,LinearEquiv.baseChange_tmul]

theorem layerIso_cancel (x : L ⊗[E] (E ⊗[K] M)) :
    layerIso p L (cancelBaseChange K E L L M x) = p.e.toLinearMap.baseChange L x := by
  rw [layerIso,LinearEquiv.trans_apply,LinearEquiv.symm_apply_apply]
  rfl

theorem lift_one (g : J.Point L) (t : M ⊗[K] A) :
    ∃ z : N ⊗[E] B, (∀ u : H.Dual, Bar.FiniteGroup.slice (j.inv.dual (upperDual E u)).lin z =
      p.e ((1:E) ⊗ₜ[K] Bar.FiniteGroup.slice u.lin t)) ∧
    Representation.specialize g.eval.toLinearMap z =
      layerIso p L (Representation.specialize
        (H.restrictPoint E L (j.hom.point g)).eval.toLinearMap t) := by
  induction t using TensorProduct.inductionOn with
  | add x y hx hy =>
    obtain ⟨a,ha,he⟩ := hx
    obtain ⟨b,hb,hf⟩ := hy
    refine ⟨a+b,fun u => ?_,?_⟩
    · rw [map_add,ha,hb,map_add,TensorProduct.tmul_add,map_add]
    rw [map_add,he,hf,map_add,map_add]
  | tmul x a =>
    refine ⟨p.e ((1:E) ⊗ₜ[K] x) ⊗ₜ[E] j.hom.pull ((1:E) ⊗ₜ[K] a),fun u => ?_,?_⟩
    · have h : (j.inv.dual (upperDual E u)).lin (j.hom.pull ((1:E) ⊗ₜ[K] a)) =
          algebraMap K E (u.lin a) := by
        change (upperDual E u).lin (j.inv.pull (j.hom.pull ((1:E) ⊗ₜ[K] a))) = _
        rw [← Hom.comp_pull,j.right]
        exact upperDual_apply u a
      rw [Bar.FiniteGroup.slice_simple,h,Bar.FiniteGroup.slice_simple,← map_smul,
        TensorProduct.smul_tmul',smul_eq_mul,mul_one,TensorProduct.tmul_smul,
        TensorProduct.smul_tmul',Algebra.smul_def,mul_one]
    rw [Representation.specialize_tmul,Representation.specialize_tmul,layerIso_tmul,
      AlgHom.toLinearMap_apply,AlgHom.toLinearMap_apply,H.restrictPoint_eval,Hom.point_eval]

theorem layer_test (g : J.Point L) (x : L ⊗[K] M) :
    W.onTest L g (layerIso p L x) =
      layerIso p L (V.onTest L (H.restrictPoint E L (j.hom.point g)) x) := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add,hx,hy]
  | tmul c x =>
    obtain ⟨z,hz,he⟩ := lift_one p g (V.coact x)
    have h : W.coact (p.e ((1:E) ⊗ₜ[K] x)) = z := by
      apply lifted_separate j
      intro u
      rw [hz]
      exact p.lifts u x
    rw [layerIso_tmul,Representation.onTest_tmul,Representation.onTest_tmul,h,he,map_smul]

end
end PhaseTwo.IsotypicStar
