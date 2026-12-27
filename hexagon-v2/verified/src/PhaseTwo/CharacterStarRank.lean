import PhaseTwo.CharacterStarSpace
import PhaseTwo.CartanStarLaw

/-! # Absolute star and comparison for arbitrary weights, including infinite ranks -/
namespace PhaseTwo.CharacterStar
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag.Data CharTwo.Lattice
open scoped TensorProduct Classical
open IsotypicStar FrobeniusAction HeightField HeightKernel
set_option autoImplicit false
set_option maxHeartbeats 780000
variable {K A M : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
    [AddCommGroup M] [Module K M] {H : AffineGroup K A}
    (V : H.frobeniusTwist.Representation M) (P : Submodule K M)
variable {E L : Type} [Field E] [Algebra K E] [Field L] [Algebra K L] [Algebra E L]
    [IsScalarTower K E L] (F : ((H.extendField E).extendField L).Flag)
variable [CharP L 2] [IsAlgClosed L] [Algebra.FiniteType K A] (red : H.Reductive)
    (hp : V.CoeffStable P)
open CartanStar (based based_mul based_one compareWeights)
include hp

theorem star_le (σ : L ≃ₐ[K] L) (a : F.P) :
    Module.rank L (eigenspace V P F a) ≤ Module.rank L (eigenspace V P F (based red F σ a)) := by
  obtain ⟨k,hk⟩ := exists_correction red V F σ
  let φ : eigenspace V P F a → eigenspace V P F (based red F σ a) :=
    fun x => ⟨test V L k (σ.toLinearMap.rTensor _ x.val),
      invariant V P hp k (permute P σ x.property.1), hk a _ x.property.2⟩
  let f := AddMonoidHom.mk' φ (fun x y => Subtype.ext (by
    change test V L k (σ.toLinearMap.rTensor _ (x.val + y.val)) =
      test V L k (σ.toLinearMap.rTensor _ x.val) + test V L k (σ.toLinearMap.rTensor _ y.val)
    rw [map_add,map_add]))
  exact rank_le_of_surjective_injective σ f σ.surjective
    (fun _ _ h => Subtype.ext ((σ.toLinearEquiv.rTensor M).injective
      (action_injective V k (congrArg Subtype.val h))))
    (fun c x => Subtype.ext (by
      change test V L k (σ.toLinearMap.rTensor _ (c • x.val)) =
        σ c • test V L k (σ.toLinearMap.rTensor _ x.val)
      rw [permute_smul,map_smul]))

theorem star_rank (σ : L ≃ₐ[K] L) (a : F.P) :
    Module.rank L (eigenspace V P F (based red F σ a)) = Module.rank L (eigenspace V P F a) := by
  refine le_antisymm ?_ (star_le V P F red hp σ a)
  have h := star_le V P F red hp σ⁻¹ (based red F σ a)
  rwa [← based_mul,inv_mul_cancel,based_one] at h

variable {D : Type} [Field D] [Algebra K D] [Algebra D L] [IsScalarTower K D L]
    (F' : ((H.extendField D).extendField L).Flag)

theorem compare_le (a : F'.P) :
    Module.rank L (eigenspace V P F (compareWeights red F F' a)) ≤
      Module.rank L (eigenspace V P F' a) := by
  obtain ⟨k,hk⟩ := CartanStar.bridge_test red F F'
  have h (x : L ⊗[K] M) (hx : x ∈ eigenspace V P F (compareWeights red F F' a)) :
      test V L k⁻¹ x ∈ eigenspace V P F' a := by
    refine ⟨invariant V P hp _ hx.1,fun t => ?_⟩
    rw [hk,← mul_apply_eq_comp,← map_mul,mul_inv_cancel_right,map_mul,mul_apply_eq_comp,
      hx.2,map_smul,character_pull,LinearEquiv.coe_coe,LinearEquiv.symm_apply_apply]
  let f := (test V L k⁻¹).restrict h
  exact f.rank_le_of_injective fun _ _ he => Subtype.ext
    (action_injective V k⁻¹ (congrArg Subtype.val he))

theorem compare_rank (a : F'.P) :
    Module.rank L (eigenspace V P F (compareWeights red F F' a)) =
      Module.rank L (eigenspace V P F' a) := by
  refine le_antisymm (compare_le V P F red hp F' a) ?_
  have h := compare_le V P F' red hp F (compareWeights red F F' a)
  rw [CartanStar.compareWeights_trans,CartanStar.compareWeights_self] at h
  exact h

end
end PhaseTwo.CharacterStar
