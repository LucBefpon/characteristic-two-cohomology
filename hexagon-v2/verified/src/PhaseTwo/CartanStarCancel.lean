import PhaseTwo.CartanStarAction
import PhaseTwo.GaloisProjectionSubmodule

/-! # Comparing geometric test actions and homogeneous subspaces in a tower -/
namespace PhaseTwo.CartanStar
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag.Data CharTwo.Lattice
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 700000

open Algebra.TensorProduct
variable {K A R : Type} [Field K] [CommRing A] [Algebra K A] [CommRing R] [Algebra K R]
    {G : AffineGroup K A}
variable {E L : Type} [Field E] [Algebra K E] [Field L] [Algebra K L]
    [Algebra E L] [IsScalarTower K E L]

theorem cancel_test_one (X : G.AlgebraAction R) (g : (G.extendField L).Point L) (x : R) :
    cancelBaseChange K E L L R
      (test (HeightField.action E X) L ((G.towerIso E L).hom.point g)
        ((1:L) ⊗ₜ[E] ((1:E) ⊗ₜ[K] x))) =
      test X L g ((1:L) ⊗ₜ[K] x) := by
  rw [test_apply,test_apply,Representation.onTest_tmul,Representation.onTest_tmul,
    one_smul,one_smul,← G.towerIso_point E L g]
  let t := (G.extendField E).restrictPoint L L ((G.towerIso E L).hom.point g)
  change cancelBaseChange K E L L R (Representation.specialize t.eval.toLinearMap
    (HeightField.rho E X ((1:E) ⊗ₜ[K] x))) =
      Representation.specialize (G.restrictPoint E L t).eval.toLinearMap (X.ρ x)
  rw [HeightField.rho_one]
  generalize X.ρ x = z
  induction z using TensorProduct.inductionOn with
  | add a b ha hb => simp only [map_add,ha,hb]
  | tmul y a =>
    rw [Scalar.tensor_tmul,Representation.specialize_tmul,Representation.specialize_tmul,
      cancelBaseChange_tmul,one_smul]
    rfl

theorem cancel_test (X : G.AlgebraAction R) (g : (G.extendField L).Point L)
    (z : L ⊗[E] (E ⊗[K] R)) :
    cancelBaseChange K E L L R
      (test (HeightField.action E X) L ((G.towerIso E L).hom.point g) z) =
      test X L g (cancelBaseChange K E L L R z) := by
  induction z using TensorProduct.inductionOn with
  | add a b ha hb => simp only [map_add,ha,hb]
  | tmul c y =>
    induction y using TensorProduct.inductionOn with
    | add a b ha hb => simp only [TensorProduct.tmul_add,map_add,ha,hb]
    | tmul b x =>
      rw [← Scalar.smul_one (c := b),TensorProduct.tmul_smul,TensorProduct.smul_tmul',
        ← Scalar.smul_one (c := b • c),map_smul,map_smul,map_smul,map_smul,
        cancel_test_one,cancelBaseChange_tmul,one_smul]

theorem cancel_space (P : Submodule K R) (z : L ⊗[E] (E ⊗[K] R)) :
    cancelBaseChange K E L L R z ∈ P.baseChange L ↔ z ∈ (P.baseChange E).baseChange L := by
  constructor
  · intro h
    have hinv : ∀ x ∈ P.baseChange L,
        (cancelBaseChange K E L L R).symm x ∈ (P.baseChange E).baseChange L := by
      rintro _ ⟨t,rfl⟩
      induction t using TensorProduct.inductionOn with
      | add a b ha hb => rw [map_add,map_add]; exact Submodule.add_mem _ ha hb
      | tmul c x =>
        rw [LinearMap.baseChange_tmul,cancelBaseChange_symm_tmul]
        exact Submodule.tmul_mem_baseChange_of_mem _
          (Submodule.tmul_mem_baseChange_of_mem _ x.property)
    have e := hinv _ h
    rwa [AlgEquiv.symm_apply_apply] at e
  rintro ⟨t,rfl⟩
  induction t using TensorProduct.inductionOn with
  | add a b ha hb => rw [map_add,map_add]; exact Submodule.add_mem _ ha hb
  | tmul c x =>
    rw [LinearMap.baseChange_tmul]
    obtain ⟨v,hv⟩ := x.property
    change cancelBaseChange K E L L R (c ⊗ₜ[E] x.val) ∈ _
    rw [← hv]
    clear hv
    induction v using TensorProduct.inductionOn with
    | add a b ha hb => rw [map_add,TensorProduct.tmul_add,map_add]; exact Submodule.add_mem _ ha hb
    | tmul b y =>
      rw [LinearMap.baseChange_tmul,cancelBaseChange_tmul]
      exact Submodule.tmul_mem_baseChange_of_mem _ y.property

end
end PhaseTwo.CartanStar
