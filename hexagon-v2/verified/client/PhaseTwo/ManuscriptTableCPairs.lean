import PhaseTwo.ManuscriptTableCAction

/-! # The exchanged pair, obstruction set and missing face in C₃ -/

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

theorem exchange :
    action red t (t.rootMap γ) = - t.rootMap δ ∧
    t.simple 1 = t.rootMap γ + action red t (t.rootMap γ) := by
  rw [act_root red t, exchanged.1, ← sub_eq_add_neg, ← map_sub, exchanged.2, β, t.rootMap_unitVec]
  exact ⟨rfl, rfl⟩

theorem diff_not_signed :
    t.rootMap γ - action red t (t.rootMap γ) ∉ d.signedRoots := by
  rw [(exchange red t).1, sub_neg_eq_add, ← map_add, d.mem_signedRoots, ← map_neg]
  rintro (h | h)
  · obtain ⟨x,hx,he⟩ := (t.mem_roots_iff red _).mp h
    exact difference.1 (t.rootMap_injective he ▸ hx)
  obtain ⟨x,hx,he⟩ := (t.mem_roots_iff red _).mp h
  exact difference.2 (t.rootMap_injective he ▸ hx)

theorem root_pair :
    Lattice.pair (t.simple 1) (signedCoroot d (t.rootMap γ)) = 1 := by
  rw [signedCoroot_of_mem_roots d (t.rootMap_mem_and_coroot red gamma_root).1,
    ← t.rootMap_unitVec, t.pair_root_eq red gamma_root]
  exact cartan_pair

theorem obstructed : t.simple 1 ∈ Omega d (action red t) := by
  obtain ⟨h,hd,_⟩ := reductive_root_hypotheses d red
  have hγ := (d.mem_signedRoots _).mpr (.inl (t.rootMap_mem_and_coroot red gamma_root).1)
  have hβ := (d.mem_signedRoots _).mpr (.inl (t.simple_mem_roots 1))
  have hsum := (exchange red t).2
  obtain ⟨hf,hm,_⟩ := omega_pair_dichotomy h.signed hd (is_weyl red t) hγ hβ hsum
  rw [root_pair red t, one_mul] at hm
  exact (mem_Omega d).mpr ⟨hf,_,hγ,hsum,hm.symm,diff_not_signed red t⟩

theorem positives : OmegaPos d (action red t) = {t.simple 1} := by
  obtain ⟨h,hd,e,⟨p⟩⟩ := reductive_root_hypotheses d red
  apply Finset.Subset.antisymm
  · exact OmegaPos_subset_J h hd (h.opposes e) e p (stable red t) (fixes red t)
  exact Finset.singleton_subset_iff.mpr
    (mem_OmegaPos.mpr ⟨obstructed red t, t.simple_mem_roots 1⟩)

theorem obstruction_count : (Omega d (action red t)).card = 2 := by
  rw [← two_mul_OmegaPos_card (d.index_geometry red).1.signed, positives red t, Finset.card_singleton]

theorem obstructions : Omega d (action red t) = {t.simple 1, -t.simple 1} := by
  have hs := (d.index_geometry red).1.signed
  have hn : t.simple 1 ≠ -t.simple 1 := fun he =>
    hs.asymmetric (t.simple_mem_roots 1) (he ▸ t.simple_mem_roots 1)
  symm
  apply Finset.eq_of_subset_of_card_le
  · exact Finset.insert_subset (obstructed red t) (Finset.singleton_subset_iff.mpr
      ((mem_Omega_neg_iff d).mp (obstructed red t)))
  rw [obstruction_count, Finset.card_pair hn]

theorem missing :
    (¬ ∃ x : Null G, FaceConclusion.{u} red d {t.simple 1} (lieAct red x) (lieU red x)) ∧
    (¬ ∃ x : Null G, FaceConclusion.{u} red d {t.simple 1} (groupAction red x) (groupU red x)) := by
  obtain ⟨hl,hg,_⟩ := cor_pairs.{u} red (d.index_geometry red).1 (stable red t)
  have he : Omega d (action red t) ≠ ∅ :=
    Finset.nonempty_iff_ne_empty.mp ⟨_,obstructed red t⟩
  exact ⟨fun h => he (hl.mp h).2, fun h => he (hg.mp h).2⟩

end
end PhaseTwo.ManuscriptTableC
