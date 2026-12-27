import PhaseTwo.IsotypicStarTransport
import PhaseTwo.CartanStarCoherence
import PhaseTwo.CartanStarMatch

/-! # The geometric weight subspace in a ground representation -/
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

/-- Use the action of the relative Frobenius twist and an absolute weight. -/
def eigenspace (a : F.P) : Submodule L (L ⊗[K] M) where
  carrier := {x | x ∈ P.baseChange L ∧ FullWeight V F a x}
  zero_mem' := ⟨Submodule.zero_mem _,fun _ => by rw [map_zero,smul_zero]⟩
  add_mem' := by
    rintro x y ⟨hx,wx⟩ ⟨hy,wy⟩
    exact ⟨Submodule.add_mem _ hx hy,fun t => by rw [map_add,wx t,wy t,smul_add]⟩
  smul_mem' := by
    rintro b x ⟨hx,wx⟩
    exact ⟨Submodule.smul_mem _ _ hx,fun t => by rw [map_smul,wx t,smul_comm]⟩

theorem mem_iff (a : F.P) (x : L ⊗[K] M) :
    x ∈ eigenspace V P F a ↔ x ∈ P.baseChange L ∧ FullWeight V F a x := Iff.rfl

theorem invariant (hp : V.CoeffStable P) (g : (H.extendField L).Point L)
    {x : L ⊗[K] M} (hx : x ∈ P.baseChange L) : test V L g x ∈ P.baseChange L := by
  obtain ⟨U,hU⟩ := Representation.induce V P.subtype P.subtype_injective
    (fun v y => by rw [Submodule.range_subtype]; exact hp v y y.property)
  obtain ⟨z,rfl⟩ := hx
  let γ := H.relativeFrobenius.point (H.restrictPoint L L g)
  exact ⟨U.onTest L γ z,((Representation.intertwines_test _ _ _).mp hU L γ z).symm⟩

omit [CharP K 2] in
theorem permute (σ : L ≃ₐ[K] L) {x : L ⊗[K] M} (hx : x ∈ P.baseChange L) :
    σ.toLinearMap.rTensor _ x ∈ P.baseChange L := by
  obtain ⟨z,rfl⟩ := hx
  refine ⟨σ.toLinearMap.rTensor _ z,?_⟩
  induction z using TensorProduct.inductionOn with
  | tmul c y => rw [LinearMap.rTensor_tmul,LinearMap.baseChange_tmul,
      LinearMap.baseChange_tmul,LinearMap.rTensor_tmul]
  | add x y hx hy => rw [map_add,map_add,hx,hy,map_add,map_add]

theorem action_injective (g : (H.extendField L).Point L) : Function.Injective (test V L g) := by
  intro x y h
  by_contra hxy
  exact test_ne V g (sub_ne_zero.mpr hxy) (by rw [map_sub,h,sub_self])

end
end PhaseTwo.CharacterStar
