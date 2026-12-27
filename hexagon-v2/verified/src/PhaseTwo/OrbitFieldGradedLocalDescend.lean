import PhaseTwo.OrbitFieldGradedLocalTower

/-! # Detecting a specified map as a homogeneous comparison by extension -/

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

theorem Comparison.descend (h : Comparison v) : Comparison u := by
  have := h.reduced
  refine ⟨?_,isReduced_of_injective (up K E L _) up_extends.injective,?_,?_,?_⟩
  · intro y
    obtain ⟨x,hx⟩ := h.onto (up K E L _ y)
    exact up_extends.range_descend up_extends u v he hx
  · intro x hx
    apply (up_extends (K := K) (E := E) (L := L)).injective
    rw [map_pow,map_zero]
    exact h.kernel _ (by rw [he,hx,map_zero])
  · intro r
    ext y
    constructor
    · rintro ⟨x,hx,rfl⟩
      apply (up_part (L := L) r _).mp
      rw [← he]
      exact h.maps ((up_part r _).mpr hx)
    intro hy
    have ht : up K E L _ y ∈ v '' (part K L m r : Set _) := by
      rw [h.image]
      exact (up_part r _).mpr hy
    obtain ⟨x,hx,hxy⟩ := ht
    obtain ⟨z,hz⟩ := Module.Projective.exists_dual_eq_one E (one_ne_zero : (1:L) ≠ 0)
    refine ⟨_,up_component r hx z,?_⟩
    rw [← up_extends.part_natural up_extends u v he z x,hxy,up_extends.part_apply,hz,one_smul]
  intro x hx y hy hxy
  apply (up_extends (K := K) (E := E) (L := L)).injective
  apply h.linear ((up_part 1 _).mpr hx) ((up_part 1 _).mpr hy)
  rw [he,he,hxy]

end
end PhaseTwo.OrbitFieldGradedLocal
