import PhaseTwo.ManuscriptEarlyElevenCells
import AstraSprint.Levi

/-! # Recognizing the parabolic Lie image -/

namespace PhaseTwo.Manuscript.Parabolic
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Extension.FaceData CharTwo.Extension2C.ParabolicSubalgebra CharTwo.Lattice
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K]
    [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
    {G : AffineGroup K A} {F : G.Flag} {d : F.Data} {p : d.RootGroups}
    {a b c : F.P}

variable {H : Subgroup (G.Point K)}

theorem lie_by_criterion (hp : p.RootSpaces) (ht : F.T.SelfCentralizing)
    (hb : F.minus ≤ H) (hr : ∀ {a : F.P}, a ∈ d.signedRoots →
      (a ∈ parabolicRoots d (simpleSet d H) ↔ line F H (-a))) :
    subgroupLie H = subLie p (parabolicRoots_subset_signedRoots d (simpleSet d H)) := by
  let hs := parabolicRoots_subset_signedRoots d (simpleSet d H)
  apply le_antisymm
  · intro x hx
    apply d.weightProj_induction
    intro a
    by_cases ha : a = 0
    · subst a
      exact subgroupLie_le_subLie p hs (ht _ (d.weightProj_weight 0 x))
    by_cases hn : d.weightProj a x = 0
    · rw [hn]
      exact Submodule.zero_mem _
    have hu := Highest.subgroupLie_weightProj_mem F d (B := H) (fun t _ hv =>
      let hm := torus_le hb (show F.T.τ t ∈ F.T.τ.range from ⟨t,rfl⟩)
      H.mul_mem (H.mul_mem hm hv) (H.inv_mem hm)) a hx
    have hw := d.weightProj_weight a x
    have ha' := d.signed_neg ((d.mem_signedRoots _).mpr (hp.support a ha _ hn hw))
    have hm := (hr ha').mpr (by rw [neg_neg];exact ⟨_,hu,hw,hn⟩)
    have hv := rootVec_weight p ha'
    rw [neg_neg] at hv
    obtain ⟨c,he⟩ := hp.multiple ha hv (rootVec_ne p hp ha') hw
    rw [he]
    exact Submodule.smul_mem _ _ (rootVec_mem_subLie p hs hm)
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  cases i with
  | inl i => exact Hull.lie_le (torus_le hb) (toralVec_mem F i)
  | inr a =>
    have ha := hs a.property
    exact whole_line hp ((hr ha).mp a.property)
      (neg_ne_zero.mpr (d.signedRoot_ne ⟨_,ha⟩)) (rootVec_weight p ha)

variable {B : Type} [CommRing B] [Algebra K B] {P : AffineGroup K B}
    {ι : P.Hom G}

omit [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] in
theorem tangent_image (hi : ι.ClosedImmersion) (sep : P.separating) :
    ι.tangent.range = subgroupLie (ι.point (R := K)).range := by
  apply le_antisymm _ (fun _ h => CharTwo.AstraSprint.Levi.tangent_lift hi h)
  rintro _ ⟨v,rfl⟩ z hz
  have he : ι.pull z = 0 := sep fun x => (hz _ ⟨x,rfl⟩).trans (map_zero _).symm
  rw [Hom.tangent_apply,he,map_zero]

end
end PhaseTwo.Manuscript.Parabolic
