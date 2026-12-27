import PhaseTwo.ManuscriptEarlyElevenString

/-! # The coefficient-one bracket as an action by a rank-one representative -/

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

theorem short_string (hs : d.RootSupport) (hd : d.NoDouble) (hb : b ∈ d.signedRoots)
    (h : pair a (signedCoroot d b) = -1) (hn : a-b ∉ d.signedRoots)
    {v : G.lie} (hv : F.T.Weight a v) (u : F.Parameter b) (w : F.Parameter c)
    (hc : c = -b) {g : G.Point K} (hg : F.Implements g (signedReflection d b))
    (he : g = u.u 1 * w.u 1 * u.u 1) :
    localAd g v = G.model.ad v u.vector := by
  subst c
  have hu : u.u 1 * g = w.u 1 * u.u 1 := by
    rw [he,← mul_assoc,← mul_assoc,← u.add,CharTwo.add_self_eq_zero,u.zero,one_mul]
  have hw := hg.adjoint hv
  rw [signedReflection_apply,h,neg_smul,one_smul,sub_neg_eq_add] at hw
  have h₁ := congrArg (fun x => d.weightProj (a+b) (localAd x v)) hu
  rw [localAd_mul,localAd_mul,projection_step hs hb hw u,linear_step hs hd hb h hn hv u,
    map_add,map_add,projection_back hs hb hv w,
    projection_step hs (d.signed_neg hb) (hv.ad u.vector_weight) w,zero_add] at h₁
  exact h₁

theorem short_plus (hs : d.RootSupport) (hd : d.NoDouble) (hb : b ∈ d.roots)
    (h : pair a (d.coroot b) = -1) (hn : a-b ∉ d.signedRoots)
    {v : G.lie} (hv : F.T.Weight a v) (r : d.Root b) :
    localAd r.n v = G.model.ad v r.plus.vector := by
  apply short_string hs hd (positive_signed hb) _ hn hv r.plus r.minus rfl _ r.representative
  · rwa [signedCoroot_of_mem_roots d hb]
  · rw [signedReflection_eq_rootReflection d hb]
    exact r.implements

theorem short_minus (hs : d.RootSupport) (hd : d.NoDouble) (hb : b ∈ d.roots)
    (h : pair a (signedCoroot d (-b)) = -1) (hn : a-(-b) ∉ d.signedRoots)
    {v : G.lie} (hv : F.T.Weight a v) (r : d.Root b) :
    localAd r.n v = G.model.ad v r.minus.vector := by
  apply short_string hs hd (negative_signed hb) h hn hv r.minus r.plus (neg_neg b).symm _
    ((Root.q_one r).symm.trans (Root.q_symm r hb 1))
  rw [signedReflection_eq_rootReflection_neg hs.signed (by rwa [neg_neg]),neg_neg]
  exact r.implements

end
end PhaseTwo.Manuscript.Parabolic
