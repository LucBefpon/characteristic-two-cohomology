import CharTwo.VertexOrbitOpenFlat
import Mathlib.RingTheory.Localization.BaseChange

/-! # Tensor tests through towers and localizations -/
namespace CharTwo.OrbitOpen
noncomputable section
set_option autoImplicit false
open Module
open scoped TensorProduct
variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T]
open TensorProduct.AlgebraTensorModule
variable [Algebra R S]

theorem Flat.trans [Algebra R T] [Algebra S T] [IsScalarTower R S T]
    (h : Flat R S) (k : Flat S T) : Flat R T := by
  intro M N _ _ _ _ f hf x y he
  have hi : Function.Injective (f.baseChange S) := by
    rw [LinearMap.baseChange_eq_lTensor]
    exact h f hf
  have heq (z : T ⊗[R] M) :
      (f.baseChange S).lTensor T ((cancelBaseChange R S S T M).symm z) =
        (cancelBaseChange R S S T N).symm (f.lTensor T z) := by
    induction z using TensorProduct.inductionOn with
    | tmul a b => rw [cancelBaseChange_symm_tmul,LinearMap.lTensor_tmul,
        LinearMap.lTensor_tmul,cancelBaseChange_symm_tmul,LinearMap.baseChange_tmul]
    | add _ _ hx hy => rw [map_add,map_add,hx,hy,map_add,map_add]
  apply (cancelBaseChange R S S T M).symm.injective
  apply k _ hi
  rw [heq,heq,he]

theorem Pure.preimage [Algebra R T] [Algebra S T] [IsScalarTower R S T]
    (h : Pure S T) {M : Type} [AddCommGroup M] [Module R M] {x y : M}
    (he : (1 : T) ⊗ₜ[R] x = (1 : T) ⊗ₜ[R] y) :
    (1 : S) ⊗ₜ[R] x = (1 : S) ⊗ₜ[R] y := by
  apply h (S ⊗[R] M)
  have hh := congrArg (cancelBaseChange R S S T M).symm he
  rwa [cancelBaseChange_symm_tmul,cancelBaseChange_symm_tmul] at hh

theorem flat_localization (P : Submonoid R) [IsLocalization P S] : Flat R S := by
  intro M N _ _ _ _ f hf
  let u := TensorProduct.mk R S M 1
  let v := TensorProduct.mk R S N 1
  have he : f.lTensor S = IsLocalizedModule.map P u v f := by
    apply IsLocalizedModule.ext P u (IsLocalizedModule.map_units v)
    apply LinearMap.ext
    intro x
    rw [LinearMap.comp_apply,LinearMap.comp_apply,IsLocalizedModule.map_apply]
    exact LinearMap.lTensor_tmul _ _ _ _
  rw [he]
  exact IsLocalizedModule.map_injective P u v f hf

theorem local_zero {M : Type} [AddCommGroup M] [Module R M] {s : R}
    [IsLocalization.Away s S] {x : M} (he : (1 : S) ⊗ₜ[R] x = 0) :
    ∃ n : ℕ, s^n • x = 0 := by
  let u := TensorProduct.mk R S M 1
  have h : u x = u 0 := he.trans (map_zero _).symm
  obtain ⟨⟨_,n,rfl⟩,hn⟩ := (IsLocalizedModule.eq_iff_exists (Submonoid.powers s) u).mp h
  exact ⟨n,hn.trans (smul_zero _)⟩

theorem local_kernel [Algebra R T] [Algebra S T] [IsScalarTower R S T]
    {s : S} [IsLocalization.Away s T] (h : Flat R T)
    {M N : Type} [AddCommGroup M] [AddCommGroup N] [Module R M] [Module R N]
    (f : M →ₗ[R] N) (hf : Function.Injective f) {x : S ⊗[R] M} (hx : f.lTensor S x = 0) :
    ∃ n : ℕ, s^n • x = 0 := by
  let w := Algebra.linearMap S T
  let u := rTensor R M w
  let v := rTensor R N w
  have hu : IsLocalizedModule (Submonoid.powers s) u := IsLocalizedModule.rTensor S _ w
  have he (z : S ⊗[R] M) : f.lTensor T (u z) = v (f.lTensor S z) := by
    induction z using TensorProduct.inductionOn with
    | tmul a b =>
      unfold u v
      rw [rTensor_tmul,LinearMap.lTensor_tmul,LinearMap.lTensor_tmul,rTensor_tmul]
    | add _ _ hx hy => rw [map_add,map_add,hx,hy,map_add,map_add]
  have hz : u x = u 0 := h f hf (by rw [he,hx,map_zero,map_zero,map_zero])
  obtain ⟨⟨_,n,rfl⟩,hn⟩ := (IsLocalizedModule.eq_iff_exists (Submonoid.powers s) u).mp hz
  exact ⟨n,hn.trans (smul_zero _)⟩

end
end CharTwo.OrbitOpen
