import PhaseTwo.CoverTwistGeometry

/-! # Reductivity under arbitrary scalar automorphisms -/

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


theorem Transport.reductive (u : Transport σ Y Z) (h : Y.Reductive) : Z.Reductive := by
  refine ⟨u.smooth h.smooth,?_,?_⟩
  · intro E _ _ _
    apply u.connected (Turn.semi σ E)
    exact h.connected (Turn σ E)
  intro E _ _ _ U hN hc hcon hp
  let v := Turn.semi σ E
  let p := u.points v
  let T := U.comap p.toMonoidHom
  have htn : T.Normal := by
    refine ⟨fun x hx g => ?_⟩
    change p (g*x*g⁻¹) ∈ U
    rw [map_mul,map_mul,map_inv]
    exact hN.conj_mem _ hx _
  have htc : Y.Closed (T : Set (Y.Point (Turn σ E))) := u.closed v hc
  have hto : Y.Connected (T : Set (Y.Point (Turn σ E))) := by
    apply u.symm.connected v.symm
    have e : (u.symm.points v.symm) ⁻¹' (T : Set (Y.Point (Turn σ E))) =
        (U : Set (Z.Point E)) := by
      ext x
      change p (p.symm x) ∈ U ↔ x ∈ U
      rw [MulEquiv.apply_symm_apply]
    rwa [e]
  have htp : Y.Unipotent T := by
    intro x hx
    obtain ⟨n,hn⟩ := hp (p x) hx
    exact ⟨n,p.injective (by rw [map_pow,hn,map_one])⟩
  have ht := h.radical (Turn σ E) T htn htc hto htp
  apply eq_bot_iff.mpr
  intro x hx
  obtain ⟨y,rfl⟩ := p.surjective x
  have hy : y ∈ T := hx
  rw [ht,Subgroup.mem_bot] at hy
  rw [hy,map_one]
  exact Subgroup.one_mem _


end
end PhaseTwo.CoverTwist
