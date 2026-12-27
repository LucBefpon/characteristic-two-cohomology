import PhaseTwo.ManuscriptTableCPairs

/-! # The actual C₃ bracket for the displayed exchanged roots -/

namespace PhaseTwo.ManuscriptTableC
noncomputable section
open CharTwo CharTwo.DegreeTable
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 150000

open CharTwo.Lattice CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.AffineGroup.AlgebraAction CharTwo.Extension.Integration CharTwo.Extension.Splitting
open CharTwo.AstraSprint.Orbit CharTwo.Extension.OrbitGeometry CharTwo.Vertex
open CharTwo.Extension.WeylInvolutions
open CharTwo.Extension CharTwo.Extension.FaceData CharTwo.Extension.FaceCartan
open CharTwo.AstraSprint.Levi CharTwo.AstraSprint.Lines
open _root_.PhaseTwo.Orbit _root_.PhaseTwo.Rep _root_.PhaseTwo.Chart _root_.PhaseTwo.ManuscriptOrbit
open scoped Classical
universe u
variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K] [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] {G : AffineGroup K A} {n : G.Point K}
    {F : G.Flag} {d : F.Data} {w : F.P ≃ₗ[ℤ] F.P}
    (red : G.Reductive) (t : HasType d (typeC 3))

include red t

theorem dominant : d.DominantRoot (t.rootMap γ) := by
  obtain ⟨h,hd,_⟩ := reductive_root_hypotheses d red
  refine ⟨h,hd,(t.rootMap_mem_and_coroot red gamma_root).1,?_⟩
  apply (d.dominant_iff_simple red _).mpr
  intro b hb
  obtain ⟨i,hi⟩ := t.simpleEquiv.surjective ⟨b,hb⟩
  have he : t.simple i = b := congrArg Subtype.val hi
  rw [← he]
  change 0 ≤ Lattice.pair (t.rootMap γ) (t.simpleCoroot i)
  rw [t.pair_rootMap_simpleCoroot]
  exact (show ∀ j : Fin 3, 0 ≤ cartanPair (typeC 3).C γ (unitVec j) by decide) i

theorem bracket {p : d.RootGroups} (h : p.RootSpaces) :
    G.model.ad (rootVec p (t.rootMap γ)) (rootVec p (action red t (t.rootMap γ))) ≠ 0 := by
  have hγ := dominant red t
  have hγs := (d.mem_signedRoots _).mpr (.inl hγ.root)
  have hδs := (d.mem_signedRoots _).mpr (.inl (t.rootMap_mem_and_coroot red delta_root).1)
  obtain ⟨g,hg⟩ := d.longest_normalizes
  change F.Implements g d.w₀.toLinearMap at hg
  have hus : ∀ a ∈ d.signedRoots, d.w₀ a ∈ d.signedRoots := by
    intro a ha
    rcases (d.mem_signedRoots _).mp ha with hpos | hneg
    · obtain ⟨x,hx,rfl⟩ := (t.mem_roots_iff red a).mp hpos
      rw [root_neg red t]
      exact signed_neg ha
    obtain ⟨x,hx,he⟩ := (t.mem_roots_iff red _).mp hneg
    have he' : a = -t.rootMap x := by rw [he,neg_neg]
    rw [he',map_neg,root_neg red t,neg_neg,he]
    exact signed_neg ha
  rw [(exchange red t).1, ad_rootVec_ne_zero_iff_weyl h hg hus hγs (signed_neg hδs),
    root_neg red t, map_neg, root_neg red t, neg_neg, rootVec_neg_pos h.support.signed p hγ.root]
  have h₁ : Lattice.pair (t.rootMap δ) (d.coroot (t.rootMap γ)) = 1 := by
    rw [t.pair_root_eq red gamma_root]
    decide
  have h₂ : t.rootMap γ + t.rootMap δ ∉ d.roots := by
    have hne := diff_not_signed red t
    rw [(exchange red t).1, sub_neg_eq_add] at hne
    exact fun hmem => hne ((d.mem_signedRoots _).mpr (.inl hmem))
  intro hz
  exact rootVec_ne h hδs (hγ.single_injective h₁ h₂ (rootVec_weight h.support.signed p hδs)
    (p := p) hz)

end
end PhaseTwo.ManuscriptTableC
