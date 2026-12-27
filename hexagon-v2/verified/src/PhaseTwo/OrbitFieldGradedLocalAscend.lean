import PhaseTwo.OrbitFieldGradedLocalDescend
import CharTwo.LocalUniversal

/-! # Persistence of the comparison under further extension -/

namespace PhaseTwo.OrbitFieldGradedLocal
noncomputable section
open CharTwo CharTwo.Symbol Multiplicity
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 780000

variable {K L A B : Type} [Field K] [Field L] [Algebra K L]
    [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    {m : Ideal A} {n : Ideal B}

open HeightField
variable {E : Type} [Field E] [Algebra K E] [Algebra E L] [IsScalarTower K E L]
variable {u : E ⊗[K] Tangent m →ₐ[E] E ⊗[K] Tangent n}
    {v : L ⊗[K] Tangent m →ₐ[L] L ⊗[K] Tangent n}
    (he : ∀ x, v (up K E L _ x) = up K E L _ (u x))

include he

theorem ascends_part (h : Comparison u) (r : ℕ) :
    v '' (part K L m r : Set _) = (part K L n r : Set _) := by
  change (((part K L m r).map v.toLinearMap) : Set (L ⊗[K] Tangent n)) = _
  suffices ht : (part K L m r).map v.toLinearMap = part K L n r by rw [ht]
  apply le_antisymm
  · rw [Submodule.map_le_iff_le_comap,part,← up_space (E := E),extend_le]
    intro x hx
    change v (up K E L _ x) ∈ part K L n r
    rw [he,up_part]
    exact h.maps hx
  rw [part,← up_space (E := E) (piece K n r),extend_le]
  intro y hy
  obtain ⟨x,hx,rfl⟩ := (show y ∈ u '' (part K E m r : Set _) by rw [h.image]; exact hy)
  exact ⟨_,(up_part r _).mpr hx,he x⟩

theorem Comparison.ascend [CharP L 2] (h : Comparison u)
    (hr : IsReduced (L ⊗[K] Tangent n)) : Comparison v := by
  refine ⟨?_,hr,?_,ascends_part he h,?_⟩
  · have hi : Submodule.span L (Set.range (up K E L (Tangent n))) ≤
        LinearMap.range v.toLinearMap := by
      apply Submodule.span_le.mpr
      rintro _ ⟨x,rfl⟩
      obtain ⟨x,rfl⟩ := h.onto x
      exact ⟨_,he x⟩
    exact fun x => hi (up_extends.spans x)
  · let b := Local.squareHom (R := L ⊗[K] Tangent m) (twice L (1 : L ⊗[K] Tangent m))
    have hk : RingHom.ker v.toRingHom ≤ RingHom.ker b := by
      rw [← OrbitField.kernel_map up_extends up_extends u v he,Ideal.map_le_iff_le_comap]
      intro x hx
      change (up K E L _ x)^2 = 0
      rw [← map_pow,h.kernel x hx,map_zero]
    exact fun x hx => hk hx
  intro x hx y hy hxy
  apply sub_eq_zero.mp
  obtain ⟨s,hs⟩ := (up_extends (K := K) (E := E) (L := L)).expand (x-y)
  rw [← hs]
  refine Finset.sum_eq_zero fun i _ => ?_
  let c := (Scalar.basis E L).coord i
  have ht : up_extends.part c x = up_extends.part c y := by
    apply h.linear (up_component 1 hx c) (up_component 1 hy c)
    rw [← up_extends.part_natural up_extends u v he,← up_extends.part_natural up_extends u v he,
      hxy]
  rw [map_sub,ht,sub_self,map_zero,smul_zero]

end
end PhaseTwo.OrbitFieldGradedLocal
