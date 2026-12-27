import PhaseTwo.IsotypicStarChange
import PhaseTwo.GaloisProjectionSubmodule

/-! # Transport of whole linear subspaces along compatible field automorphisms -/
namespace PhaseTwo.IsotypicStar
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag.Data CharTwo.Lattice
open scoped TensorProduct Classical
set_option autoImplicit false
set_option maxHeartbeats 700000

open TensorProduct.AlgebraTensorModule
variable {K E L M : Type} [Field K] [Field E] [Field L] [Algebra K E]
    [Algebra E L] [Algebra K L] [IsScalarTower K E L] [AddCommGroup M] [Module K M]
    {τ : E ≃ₐ[K] E} {σ : L ≃ₐ[K] L}
    (h : ∀ b, σ (algebraMap E L b) = algebraMap E L (τ b))


def rise (L : Type) [Field L] [Algebra K L] [Algebra E L] [IsScalarTower K E L]
    (P : Submodule E (E ⊗[K] M)) : Submodule L (L ⊗[K] M) :=
  (P.baseChange L).map (cancelBaseChange K E L L M).toLinearMap

theorem rise_cancel (P : Submodule E (E ⊗[K] M)) (x : L ⊗[E] (E ⊗[K] M)) :
    cancelBaseChange K E L L M x ∈ rise L P ↔ x ∈ P.baseChange L := by
  constructor
  · rintro ⟨y,hy,he⟩
    exact ((cancelBaseChange K E L L M).injective he) ▸ hy
  exact fun h => ⟨_,h,rfl⟩

include h in
theorem permute_tower (a : L) (x : E ⊗[K] M) :
    σ.toLinearMap.rTensor M (cancelBaseChange K E L L M (a ⊗ₜ[E] x)) =
      cancelBaseChange K E L L M (σ a ⊗ₜ[E] τ.toLinearMap.rTensor M x) := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => simp only [TensorProduct.tmul_add,map_add,hx,hy]
  | tmul b x =>
    rw [cancelBaseChange_tmul,LinearMap.rTensor_tmul,LinearMap.rTensor_tmul,cancelBaseChange_tmul]
    change σ (b • a) ⊗ₜ[K] x = (τ b • σ a) ⊗ₜ[K] x
    rw [Algebra.smul_def,Algebra.smul_def,map_mul,h]

include h in
theorem permute_space {P Q : Submodule E (E ⊗[K] M)}
    (hp : ∀ x ∈ P, τ.toLinearMap.rTensor M x ∈ Q)
    {x : L ⊗[K] M} (hx : x ∈ rise L P) :
    σ.toLinearMap.rTensor M x ∈ rise L Q := by
  obtain ⟨y,hy,rfl⟩ := hx
  obtain ⟨z,rfl⟩ := hy
  change σ.toLinearMap.rTensor M (cancelBaseChange K E L L M (P.subtype.baseChange L z)) ∈ _
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add,map_add,map_add]; exact Submodule.add_mem _ hx hy
  | tmul a x =>
    rw [LinearMap.baseChange_tmul,permute_tower h,rise_cancel]
    exact Submodule.tmul_mem_baseChange_of_mem _ (hp _ x.property)

end
end PhaseTwo.IsotypicStar
