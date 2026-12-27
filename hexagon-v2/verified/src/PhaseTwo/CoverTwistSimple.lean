import PhaseTwo.CoverTwistReductive
import PhaseTwo.CoverTwistIsogeny

/-! # Transport of simple connectedness and simply connected covers -/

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

/-- Transport back the inverse of a transported isomorphism. -/
theorem reflect_iso (u : Transport σ Y Z) (w : Transport σ.symm X W)
    (ρ : X.Hom Z) (e : W.Isomorphism Y) (he : e.hom = w.map u.symm ρ) :
    ∃ j : X.Isomorphism Z, j.hom = ρ := by
  let h := u.map w.symm e.inv
  refine ⟨⟨ρ,h,?_,?_⟩,rfl⟩
  · apply Hom.ext
    apply AlgHom.ext
    intro a
    apply w.ring.injective
    change w.ring (ρ.pull (h.pull a)) = w.ring a
    rw [← w.map_pull u.symm ρ,← he]
    change e.hom.pull (u.ring.symm (u.ring (e.inv.pull (w.ring a)))) = _
    rw [RingEquiv.symm_apply_apply]
    exact DFunLike.congr_fun (congrArg Hom.pull e.left) _
  apply Hom.ext
  apply AlgHom.ext
  intro c
  change u.ring (e.inv.pull (w.ring (ρ.pull c))) = c
  rw [← w.map_pull u.symm ρ,← he]
  exact (congrArg u.ring (DFunLike.congr_fun (congrArg Hom.pull e.right) _)).trans
    (u.ring.apply_symm_apply c)

/-- An arbitrary central isogeny onto the conjugate is returned to the
original target by the inverse scalar automorphism. -/
theorem simply (u : Transport σ Y Z) (h : DerivedCover.SimplyConnected Y) :
    DerivedCover.SimplyConnected Z := by
  intro A _ _ _ X ρ red hc
  let w := Turn.transport σ.symm X
  let := Turn.finite_type σ.symm.symm A
  obtain ⟨j,hj⟩ := h (w.map u.symm ρ) (w.reductive red) (w.isogeny u.symm hc)
  exact u.reflect_iso w ρ j hj

theorem cover (u : Transport σ Y Z) (t : Transport σ X W)
    {π : Y.Hom X} (hπ : DerivedCover.SchemeCover π) :
    DerivedCover.SchemeCover (u.map t π) :=
  ⟨u.reductive hπ.reductive,u.isogeny t hπ.isogeny,u.simply hπ.simply⟩

end Transport


end
end PhaseTwo.CoverTwist
