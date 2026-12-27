import PhaseTwo.CoverTwistTransport

/-! # Semilinear transport of smoothness, closed sets and connectedness -/

namespace PhaseTwo.CoverTwist
noncomputable section
open CharTwo CharTwo.AffineGroup
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 700000

variable {K L : Type} [Field K] [Field L] [Algebra K L]
    {A B C D R S : Type}
    [CommRing A] [Algebra L A] [CommRing B] [Algebra L B]
    [CommRing C] [Algebra L C] [CommRing D] [Algebra L D]
    [CommRing R] [Algebra L R] [CommRing S] [Algebra L S]
    {σ : L ≃ₐ[K] L}
    {X : AffineGroup L A} {Y : AffineGroup L B}
    {Z : AffineGroup L C} {W : AffineGroup L D}


namespace Transport
variable (u : Transport σ Y Z)
include u

theorem smooth (h : Y.Smooth) : Z.Smooth := by
  intro R S _ _ _ _ p hp hk f
  let f' := u.scalar.symm.map (Turn.semi σ S).symm f
  obtain ⟨g,hg⟩ := h (Turn.map σ p) hp hk f'
  refine ⟨u.scalar.map (Turn.semi σ R) g,?_⟩
  apply AlgHom.ext
  intro c
  obtain ⟨b,rfl⟩ := u.ring.surjective c
  rw [AlgHom.comp_apply,u.scalar.map_apply (Turn.semi σ R)]
  exact DFunLike.congr_fun hg b

variable {E F : Type} [Field E] [Algebra L E] [Field F] [Algebra L F]
    {v : E ≃+* F}

theorem closed (hv : Semi σ v) {T : Set (Z.Point F)} (h : Z.Closed T) :
    Y.Closed (u.points hv ⁻¹' T) := by
  intro x hx
  obtain ⟨f,⟨n,a,c,hf⟩,hn,hz⟩ := h _ hx
  refine ⟨fun y => v.symm (f (u.points hv y)),⟨n,u.ring.symm ∘ a,v.symm ∘ c,?_⟩,?_,?_⟩
  · intro y
    apply v.injective
    rw [RingEquiv.apply_symm_apply,hf,map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul,Function.comp_apply,Function.comp_apply,RingEquiv.apply_symm_apply,
      ← u.eval hv y,RingEquiv.apply_symm_apply]
  · exact (map_ne_zero_iff _ v.symm.injective).mpr hn
  intro y hy
  exact (congrArg v.symm (hz _ hy)).trans (map_zero v.symm)

theorem connected (hv : Semi σ v) {T : Set (Z.Point F)}
    (h : Y.Connected (u.points hv ⁻¹' T)) : Z.Connected T := by
  refine ⟨h.1.image (u.points hv) |>.mono (Set.image_preimage_subset _ _),?_⟩
  intro P Q hp hq hle hdis
  have le : u.points hv ⁻¹' T ⊆ u.points hv ⁻¹' P ∪ u.points hv ⁻¹' Q := fun _ hx => hle hx
  have dis : (u.points hv ⁻¹' T ∩ u.points hv ⁻¹' P ∩ u.points hv ⁻¹' Q) = ∅ := by
    rw [← Set.preimage_inter,← Set.preimage_inter,hdis,Set.preimage_empty]
  have lift (D : Set (Z.Point F)) (e : u.points hv ⁻¹' T ⊆ u.points hv ⁻¹' D) : T ⊆ D := by
    intro x hx
    obtain ⟨y,rfl⟩ := (u.points hv).surjective x
    exact e hx
  exact (h.2 _ _ (u.closed hv hp) (u.closed hv hq) le dis).imp (lift P) (lift Q)

end Transport


end
end PhaseTwo.CoverTwist
