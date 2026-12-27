import PhaseTwo.ManuscriptEarlyElevenAction

/-! # Constructing the normalized Chevalley constants used by Proposition 11.8 -/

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

open CharTwo.Extension.WeylInvolutions hiding rootVec rootVec_of_pos rootVec_of_neg
open CharTwo.Extension.Rigidity
open CharTwo.Extension2C.ParabolicNonzeroWeights

theorem normalized_side (hp : p.RootSpaces) (hd : d.NoDouble) (hu : Coherent p)
    (ha : a ∈ d.signedRoots) (hb : b ∈ d.signedRoots)
    (hc : a+b ∈ d.signedRoots) (h : pair a (signedCoroot d b) = -1)
    (hn : a-b ∉ d.signedRoots) :
    G.model.ad (rootVec p a ha) (rootVec p b hb) = rootVec p (a+b) hc := by
  have he : signedReflection d b a = a+b := by
    rw [signedReflection_apply,h,neg_smul,one_smul,sub_neg_eq_add]
  have hf : -a - (-b) ∉ d.signedRoots := by
    intro hx
    exact hn (by simpa only [neg_sub,neg_sub_neg] using d.signed_neg hx)
  have hv := rootVec_weight p ha
  rcases (d.mem_signedRoots _).mp hb with hb'|hb'
  · rw [signedReflection_eq_rootReflection d hb'] at he
    have hx : pair (-a) (signedCoroot d (-b)) = -1 := by
      rw [signedCoroot_neg hp.support.signed hb,neg_pair,pair_neg,neg_neg,h]
    rw [rootVec_of_pos p hb',← short_minus hp.support hd hb' hx hf hv]
    exact (all_action hp hd hu b hb').at_root ha hc he
  · rw [signedReflection_eq_rootReflection_neg hp.support.signed hb'] at he
    have hx : pair (-a) (d.coroot (-b)) = -1 := by
      rw [signedCoroot_of_neg_mem_roots hp.support.signed hb',pair_neg] at h
      rw [neg_pair,h]
    have h' : rootVec p b hb = (p.root (-b) hb').plus.vector := by
      unfold rootVec
      rw [dite_eq_right (fun h => hp.support.signed.asymmetric h hb')]
    rw [h',← short_plus hp.support hd hb' hx hf hv]
    exact (all_action hp hd hu (-b) hb').at_root ha hc he

theorem normalized (hp : p.RootSpaces) (hd : d.NoDouble) (hu : Coherent p) :
    ChevalleyNormalized p hp := by
  intro a b ha hb hc hn hne
  apply smul_left_injective K (rootVec_ne p hp hc)
  change bracketCoeff p hp a b • rootVec p (a+b) hc = (1:K) • rootVec p (a+b) hc
  rw [← ad_rootVec_eq_bracketCoeff p hp ha hb hc,one_smul]
  rcases string_side hp.support hd ha hb hc hn hne with h|h
  · exact normalized_side hp hd hu ha hb hc h hn
  · have hc' : b+a ∈ d.signedRoots := by rwa [add_comm]
    have hn' : b-a ∉ d.signedRoots := fun e => hn (by simpa only [neg_sub] using d.signed_neg e)
    have hx := normalized_side hp hd hu hb ha hc' h hn'
    rw [G.model.ad_symm]
    simpa only [add_comm b a] using hx

theorem chevalley (d : F.Data) (red : G.Reductive) :
    ∃ (p : d.RootGroups) (hp : p.RootSpaces), ChevalleyNormalized p hp := by
  let := red.domain
  obtain ⟨rank,hd⟩ := root_structure K G red F d
  obtain ⟨p,hp,hu⟩ := coherent rank hd
  exact ⟨p,hp,normalized hp hd hu⟩

end
end PhaseTwo.Manuscript.Parabolic
