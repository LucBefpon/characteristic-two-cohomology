import PhaseTwo.ManuscriptEarlyElevenFrame

/-! # Cartan possibilities needed for Chevalley coordinates -/

namespace PhaseTwo.Manuscript.Parabolic
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Extension.FaceData CharTwo.Extension2C.ParabolicSubalgebra CharTwo.Lattice
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {K A : Type} [Field K] [Infinite K]
    [CommRing A] [Algebra K A]
    {G : AffineGroup K A} {F : G.Flag} {d : F.Data} {p : d.RootGroups}
    {a b c : F.P}

open CharTwo.Extension.WeylInvolutions
open CharTwo.Extension.Rigidity
open CharTwo.Extension2C.ParabolicNonzeroWeights

omit [Infinite K] in
theorem no_simple_difference (ha : a ∈ simpleRoots d.roots) (hb : b ∈ simpleRoots d.roots) :
    a - b ∉ d.signedRoots := by
  intro h
  rcases (d.mem_signedRoots _).mp h with h|h
  · exact (mem_simpleRoots.mp ha).2 _ h _ (mem_simpleRoots.mp hb).1 (sub_add_cancel _ _)
  · rw [neg_sub] at h
    exact (mem_simpleRoots.mp hb).2 _ h _ (mem_simpleRoots.mp ha).1 (sub_add_cancel _ _)

theorem string_side (hs : d.RootSupport) (hd : d.NoDouble)
    (ha : a ∈ d.signedRoots) (hb : b ∈ d.signedRoots)
    (hc : a+b ∈ d.signedRoots) (hn : a-b ∉ d.signedRoots) (hne : a ≠ b) :
    pair a (signedCoroot d b) = -1 ∨ pair b (signedCoroot d a) = -1 := by
  have hno : a ≠ -b := fun e => d.signedRoot_ne ⟨_,hc⟩ (by change a+b = 0;rw [e,neg_add_cancel])
  have hu := pair_mul_pair_bounds hs.signed hd ha hb hne hno
  have hz := pair_zero_iff_signed hs.signed ha hb
  have hx : pair a (signedCoroot d b) ≠ 0 := by
    intro h
    apply hn
    have hm := signedReflection_mem_signedRoots hs.signed hb hc
    rw [signedReflection_apply,add_pair,h,pair_signedCoroot_self hs.signed hb,zero_add] at hm
    convert hm using 1
    abel
  have hy := mt hz.mpr hx
  have hx' : pair a (signedCoroot d b) ≠ 1 := by
    intro h
    apply hn
    simpa only [signedReflection_apply,h,one_smul] using signedReflection_mem_signedRoots hs.signed hb ha
  have hy' : pair b (signedCoroot d a) ≠ 1 := by
    intro h
    apply hn
    simpa only [signedReflection_apply,h,one_smul,neg_sub] using
      d.signed_neg (signedReflection_mem_signedRoots hs.signed ha hb)
  by_contra! h
  rcases lt_or_gt_of_ne hx with h₁|h₁ <;> rcases lt_or_gt_of_ne hy with h₂|h₂
  · have h₃ : pair a (signedCoroot d b) ≤ -2 := by omega
    have h₄ : pair b (signedCoroot d a) ≤ -2 := by omega
    nlinarith
  · exact hu.1.not_gt (mul_neg_of_neg_of_pos h₁ h₂)
  · exact hu.1.not_gt (mul_neg_of_pos_of_neg h₁ h₂)
  · have h₃ : 2 ≤ pair a (signedCoroot d b) := by omega
    have h₄ : 2 ≤ pair b (signedCoroot d a) := by omega
    nlinarith

end
end PhaseTwo.Manuscript.Parabolic
