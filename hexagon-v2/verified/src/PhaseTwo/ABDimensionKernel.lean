import PhaseTwo.ABDimensionLinear

/-! # Exactness under extension of scalars for a linear map between arbitrary vector spaces -/

namespace PhaseTwo.ABDimension
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.Local
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 850000
variable {K E M N : Type} [Field K] [Field E] [Algebra K E]
    [AddCommGroup M] [Module K M] [AddCommGroup N] [Module E N]
variable {P Q : Type} [AddCommGroup P] [Module K P] [AddCommGroup Q] [Module E Q]


theorem split_range (f : M →ₗ[K] P) : ∃ g : P →ₗ[K] M, ∀ x, f (g (f x)) = f x := by
  obtain ⟨r,hr⟩ := f.range.subtype.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr f.range.injective_subtype)
  have hs' : Function.Surjective f.rangeRestrict := by
    rintro ⟨_,x,rfl⟩
    exact ⟨x,rfl⟩
  obtain ⟨s,hs⟩ := f.rangeRestrict.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr hs')
  refine ⟨s.comp r,fun x => ?_⟩
  have hx : r (f x) = f.rangeRestrict x := LinearMap.congr_fun hr (f.rangeRestrict x)
  rw [LinearMap.comp_apply,hx]
  exact congrArg Subtype.val (LinearMap.congr_fun hs (f.rangeRestrict x))

theorem base_kernel (E : Type) [Field E] [Algebra K E] (f : M →ₗ[K] P) :
    f.ker.baseChange E = (f.baseChange E).ker := by
  apply le_antisymm
  · rintro _ ⟨x,rfl⟩
    have hz : f.comp f.ker.subtype = 0 := LinearMap.ext fun y => y.property
    rw [LinearMap.mem_ker, ← LinearMap.comp_apply, ← LinearMap.baseChange_comp,hz,
      LinearMap.baseChange_zero,LinearMap.zero_apply]
  obtain ⟨g,hg⟩ := split_range f
  let p : M →ₗ[K] f.ker := (LinearMap.id - g.comp f).codRestrict _ (fun x => by
    change f (x - g (f x)) = 0
    rw [map_sub,hg,sub_self])
  have he : f.ker.subtype.comp p = LinearMap.id - g.comp f := rfl
  intro x hx
  refine ⟨p.baseChange E x,?_⟩
  change f.baseChange E x = 0 at hx
  rw [← LinearMap.comp_apply,← LinearMap.baseChange_comp,he,LinearMap.baseChange_sub,
    LinearMap.baseChange_id,LinearMap.baseChange_comp,LinearMap.sub_apply,
    LinearMap.comp_apply,hx,map_zero,sub_zero,LinearMap.id_apply]

theorem kernel_commutes (f : M →ₗ[K] P) (g : N →ₗ[E] Q)
    (e : E ⊗[K] M ≃ₗ[E] N) (j : E ⊗[K] P ≃ₗ[E] Q)
    (h : ∀ c x, g (e (c ⊗ₜ[K] x)) = j (c ⊗ₜ[K] (f x))) :
    (f.ker.baseChange E).map e.toLinearMap = g.ker := by
  have hn (x : E ⊗[K] M) : g (e x) = j (f.baseChange E x) := by
    induction x using TensorProduct.inductionOn with
    | tmul c x => exact h c x
    | add x y hx hy => rw [map_add,map_add,hx,hy,map_add,map_add]
  rw [base_kernel]
  apply le_antisymm
  · rintro _ ⟨x,hx,rfl⟩
    change g (e x) = 0
    rw [hn,LinearMap.mem_ker.mp hx,map_zero]
  intro y hy
  obtain ⟨x,rfl⟩ := e.surjective y
  refine ⟨x,?_,rfl⟩
  change f.baseChange E x = 0
  exact j.injective ((hn x).symm.trans ((LinearMap.mem_ker.mp hy).trans (map_zero j).symm))

end
end PhaseTwo.ABDimension
