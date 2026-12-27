import PhaseTwo.HeightImageComponent
import PhaseTwo.DLeviComparison

/-! # Proper subgroups in irreducible root systems -/

namespace PhaseTwo.HeightImage
noncomputable section
open CharTwo CharTwo.Lattice CharTwo.AffineGroup CharTwo.AffineGroup.Flag
open CharTwo.AstraSprint.Levi CharTwo.AffineGroup.Flag.Data
open _root_.PhaseTwo.HeightLevi
set_option autoImplicit false
set_option maxHeartbeats 750000

variable {K A B : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    {H : AffineGroup K A} {G : AffineGroup K B} {F : H.Flag} {P : G.Flag}
    {ι : H.Hom G} {e : F.P ≃ₗ[ℤ] P.P}


theorem signed_image (d : F.Data) (u : P.Data) {b : P.P}
    (hb : b ∈ d.roots.image (imageRoot u e)) : e.symm b ∈ d.signedRoots := by
  obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hb
  rw [d.mem_signedRoots]
  unfold imageRoot
  split
  · rw [e.symm_apply_apply]
    exact Or.inl ha
  rw [map_neg,e.symm_apply_apply,neg_neg]
  exact Or.inr ha

theorem id_matches (P : G.Flag) :
    Matches (Hom.id G) (LinearEquiv.refl ℤ P.P) := by
  intro t
  have ht : pullPoints K (LinearEquiv.refl ℤ P.P).symm.toLinearMap t = t :=
    funext fun i => character_unit t i
  rw [ht]
  rfl

variable [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] [Algebra.FiniteType K B]
    (redH : H.Reductive) (redG : G.Reductive) (hi : ι.ClosedImmersion) (h : Matches ι e)
    (d : F.Data) (u : P.Data)

include redH redG hi h

theorem outside_nonempty (hp : ¬ Function.Surjective (ι.point (R := K))) :
    (outside d u e).Nonempty := by
  by_contra hn
  have hm (b) (hb : b ∈ u.roots) : e.symm b ∈ d.signedRoots := by
    apply signed_image d u
    exact Classical.byContradiction fun he => hn ⟨b,Finset.mem_sdiff.mpr ⟨hb,he⟩⟩
  have hr := DLevi.range_le (a := u) (d := u) (b := d) redG redG redH
    (id_matches P) h hi (by
      intro b hb
      refine ⟨hb,?_⟩
      change e.symm b ∈ d.signedRoots
      rcases (u.mem_signedRoots b).mp hb with h₁|h₂
      · exact hm _ h₁
      have he := hm _ h₂
      rw [map_neg,d.mem_signedRoots,neg_neg] at he
      exact (d.mem_signedRoots _).mpr he.symm)
  exact hp fun x => hr (show x ∈ ((Hom.id G).point (R := K)).range from ⟨x,rfl⟩)

theorem no_positive (hp : ¬ Function.Surjective (ι.point (R := K)))
    (hir : u.IndecomposableRoots u.roots) {a : F.P} (ha : Retained d u e a) :
    absolute d a = 0 := by
  obtain ⟨b,hb⟩ := outside_nonempty redH redG hi h d u hp
  obtain ⟨hr,hn⟩ := Finset.mem_sdiff.mp hb
  rw [(retained_iff redH redG hi h d u a).mp ha]
  apply Finset.sum_eq_zero
  intro c hc
  by_contra hne
  exact hn (ha c hc (mt abs_eq_zero.mpr hne) (component_maximal hir (Finset.Subset.refl _) hc hr))

/- A proper closed immersion of affine schemes cannot be onto on field
points when the ambient scheme is reduced and the field algebraically closed. -/
omit redH hi h [Algebra.FiniteType K A] in
theorem not_surjective (hp : ¬ Function.Injective ι.pull) :
    ¬ Function.Surjective (ι.point (R := K)) := by
  intro hs
  apply hp
  intro a b he
  apply G.separating_of_smooth redG.smooth
  intro g
  obtain ⟨z,rfl⟩ := hs g
  rw [Hom.point_eval,Hom.point_eval,he]


end
end PhaseTwo.HeightImage
