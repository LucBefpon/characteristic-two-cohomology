import PhaseTwo.ManuscriptEarlyElevenFrame

/-! # The adjoint action on a string of length two -/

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

open CharTwo.Extension.WeylInvolutions
open CharTwo.Extension.Rigidity
open CharTwo.Extension2C.ParabolicNonzeroWeights

omit [Algebra.FiniteType K A] [CharP K 2] in
theorem no_higher (hs : d.RootSupport) (hd : d.NoDouble) (hb : b ∈ d.signedRoots)
    (h : pair a (signedCoroot d b) = -1) (hn : a-b ∉ d.signedRoots)
    {j : ℕ} (hj : 2 ≤ j) :
    a + (j : ℤ) • b ∉ d.signedRoots := by
  intro hx
  have hp := pair_signedCoroot_self hs.signed hb
  have hu := (abs_pair_le_three hs.signed hd hx hb).2
  rw [add_pair,smul_pair,h,hp] at hu
  have hj' : j = 2 := by omega
  subst j
  apply hn
  have hw := signedReflection_mem_signedRoots hs.signed hb hx
  rw [signedReflection_apply,add_pair,smul_pair,h,hp] at hw
  rw [show (-1:ℤ) + ((2:ℕ):ℤ)*2 = 3 from rfl] at hw
  convert hw using 1
  abel

theorem linear_step (hs : d.RootSupport) (hd : d.NoDouble) (hb : b ∈ d.signedRoots)
    (h : pair a (signedCoroot d b) = -1) (hn : a-b ∉ d.signedRoots)
    {v : G.lie} (hv : F.T.Weight a v) (u : F.Parameter b) :
    localAd (u.u 1) v = v + G.model.ad v u.vector := by
  obtain ⟨n,hn',he⟩ := u.expansion_large v 2
  rw [he,← Finset.sum_subset (Finset.range_mono hn') (fun j _ hj => ?_)]
  · simp only [Finset.sum_range_succ,Finset.sum_range_zero,zero_add,one_pow,one_smul,
      u.term_zero,u.term_one]
  have hz : u.term v j = 0 := by
    by_contra hne
    have ha : a + (j : ℤ) • b ≠ 0 := by
      intro h₀
      have hp := congrArg (fun z => pair z (signedCoroot d b)) h₀
      rw [add_pair,smul_pair,h,pair_signedCoroot_self hs.signed hb,zero_pair] at hp
      omega
    exact no_higher hs hd hb h hn (Nat.le_of_not_lt (mt Finset.mem_range.mpr hj))
      ((d.mem_signedRoots _).mpr (hs _ ha _ hne (u.term_weight hv j)))
  rw [hz,smul_zero]

theorem projection_step (hs : d.RootSupport) (hb : b ∈ d.signedRoots)
    {v : G.lie} (hv : F.T.Weight a v) (u : F.Parameter b) :
    d.weightProj a (localAd (u.u 1) v) = v := by
  obtain ⟨n,hn,he⟩ := u.expansion v
  rw [he,map_sum,Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr (by omega : 0 < n))]
  · rw [one_pow,one_smul,u.term_zero,d.weightProj_same hv]
  intro j _ hj
  rw [one_pow,one_smul]
  apply d.weightProj_other _ (u.term_weight hv j)
  intro h
  have hp := congrArg (fun z => pair z (signedCoroot d b)) h
  rw [add_pair,smul_pair,pair_signedCoroot_self hs.signed hb] at hp
  omega

theorem projection_back (hs : d.RootSupport) (hb : b ∈ d.signedRoots)
    {v : G.lie} (hv : F.T.Weight a v) (u : F.Parameter (-b)) :
    d.weightProj (a+b) (localAd (u.u 1) v) = 0 := by
  obtain ⟨n,_,he⟩ := u.expansion v
  rw [he,map_sum]
  refine Finset.sum_eq_zero (fun j _ => ?_)
  rw [one_pow,one_smul]
  apply d.weightProj_other _ (u.term_weight hv j)
  intro h
  have hp := congrArg (fun z => pair z (signedCoroot d b)) h
  rw [add_pair,add_pair,smul_pair,neg_pair,pair_signedCoroot_self hs.signed hb] at hp
  omega

end
end PhaseTwo.Manuscript.Parabolic
