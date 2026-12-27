import PhaseTwo.LayerSplitArrow

/-! # Restricting a direct sum on the middle term induces direct sums at both ends -/

namespace PhaseTwo.LayerSplit
noncomputable section
open CharTwo CharTwo.AffineGroup HeightKernel HeightField GroundSequence Isotypic
open scoped TensorProduct Classical
set_option autoImplicit false
set_option maxHeartbeats 620000
variable {K A M N D : Type} [Field K] [CommRing A] [Algebra K A]
    [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N] [AddCommGroup D] [Module K D]
    {H : AffineGroup K A} {V : H.Representation M} {W : H.Representation N}
    {Z : H.Representation D} {i : M →ₗ[K] N} {f : N →ₗ[K] D}
    {P : Submodule K M} {Q : Submodule K N} {R : Submodule K D}
    {e : SplitExact V W Z i f}

variable {I : Type} {U : I → Submodule K M} {T : I → Submodule K N} {Y : I → Submodule K D}

theorem independent {i : M →ₗ[K] N} (hi : Function.Injective i) (h : iSupIndep T)
    (he : ∀ l, (U l).map i ≤ T l) : iSupIndep U := by
  intro l
  apply Submodule.disjoint_def.mpr
  intro x hx hrest
  apply hi
  rw [map_zero]
  refine Submodule.disjoint_def.mp (h l) (i x) (he l ⟨x,hx,rfl⟩) ?_
  have hm : (⨆ j, ⨆ _ : j ≠ l, U j).map i ≤ (⨆ j, ⨆ _ : j ≠ l, T j) := by
    simp only [Submodule.map_iSup]
    exact iSup_mono fun j => iSup_mono fun _ => he j
  exact hm ⟨x,hrest,rfl⟩

theorem spanning {i : M →ₗ[K] N} (hi : Function.Surjective i) (h : (⨆ l, U l) = ⊤)
    (he : ∀ l, (U l).map i ≤ T l) : (⨆ l, T l) = ⊤ := by
  have hm : (⨆ l, U l).map i ≤ (⨆ l, T l) := by
    rw [Submodule.map_iSup]
    exact iSup_mono he
  rw [h,Submodule.map_top,LinearMap.range_eq_top.mpr hi] at hm
  exact top_unique hm

theorem family (h : ∀ l, Compatible e (U l) (T l) (Y l))
    (hi : iSupIndep T) (hf : (⨆ l, T l) = ⊤) :
    (iSupIndep U ∧ (⨆ l, U l) = ⊤) ∧ (iSupIndep Y ∧ (⨆ l, Y l) = ⊤) := by
  have hleft : Function.Surjective e.retract := fun x => ⟨i x,LinearMap.congr_fun e.left x⟩
  have hright : Function.Injective e.lift := Function.LeftInverse.injective
    (g := f) fun x => LinearMap.congr_fun e.right x
  exact ⟨⟨independent e.injective hi (fun l => (h l).inclusion),
    spanning hleft hf (fun l => (h l).retraction)⟩,
    independent hright hi (fun l => (h l).section_map),
    spanning e.surjective hf (fun l => (h l).projection)⟩
end
end PhaseTwo.LayerSplit
