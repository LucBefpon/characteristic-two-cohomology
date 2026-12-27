import PhaseTwo.ManuscriptEarlyElevenNormalized
import CharTwo.LocalResidualTransport

/-! # Simultaneous sign change for two signed roots in a nonzero bracket -/

namespace PhaseTwo.ManuscriptDegrees
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Lattice
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 950000
set_option synthInstance.maxHeartbeats 120000

namespace Opposition
open CharTwo.Extension.FaceData CharTwo.Extension2C.ParabolicSubalgebra
open CharTwo.Extension.WeylInvolutions hiding rootVec rootVec_of_pos rootVec_of_neg
open CharTwo.Extension.Rigidity
open CharTwo.Extension2C.ParabolicNonzeroWeights
open PhaseTwo.Manuscript.Parabolic

variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K]
    [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
    {G : AffineGroup K A} {F : G.Flag} {d : F.Data} {p : d.RootGroups}
    {a b c : F.P}

variable (hp : p.RootSpaces) (hd : d.NoDouble) (hu : Coherent p)
include hp hd hu

omit [Algebra.FiniteType K A] in
theorem reflect (ha : a ∈ d.signedRoots) :
    ∃ (g : G.Point K) (w : Module.End ℤ F.P), Permutes p g w ∧ w a = -a ∧
      ∀ x, w x = x - pair x (signedCoroot d a) • a := by
  have ex : ∃ (g : G.Point K) (w : Module.End ℤ F.P), Permutes p g w ∧
      ∀ x, w x = signedReflection d a x := by
    rcases (d.mem_signedRoots _).mp ha with h|h
    · exact ⟨_,_,all_action hp hd hu a h,fun x => (DFunLike.congr_fun (signedReflection_eq_rootReflection d h) x).symm⟩
    exact ⟨_,_,all_action hp hd hu (-a) h,fun x =>
      (DFunLike.congr_fun (signedReflection_eq_rootReflection_neg hp.support.signed h) x).symm⟩
  obtain ⟨g,w,hg,h⟩ := ex
  refine ⟨g,w,hg,?_,fun x => (h x).trans (signedReflection_apply d _ _)⟩
  rw [h,signedReflection_apply,pair_signedCoroot_self hp.support.signed ha]
  abel

omit [Algebra.FiniteType K A] in
theorem two_roots (ha : a ∈ d.signedRoots) (hc : c ∈ d.signedRoots)
    (h : pair a (signedCoroot d c) = 0 ∨ 2 < pair a (signedCoroot d c)) :
    ∃ (g : G.Point K) (w : Module.End ℤ F.P), Permutes p g w ∧ w a = -a ∧ w c = -c := by
  obtain ⟨g,w,hg,hwa,hw⟩ := reflect hp hd hu ha
  obtain ⟨k,v,hk,hvc,hv⟩ := reflect hp hd hu hc
  rcases h with h|h
  · have hl := (pair_zero_iff_signed hp.support.signed ha hc).mp h
    refine ⟨_,_,hg.mul hk,?_,?_⟩
    · change w (v a) = -a
      rw [hv,h,zero_smul,sub_zero,hwa]
    change w (v c) = -c
    rw [hvc,map_neg,hw,hl,zero_smul,sub_zero]
  have ha' : a ≠ c := by
    rintro rfl
    rw [pair_signedCoroot_self hp.support.signed ha] at h
    omega
  have hn : a ≠ -c := by
    intro he
    rw [he,neg_pair,pair_signedCoroot_self hp.support.signed hc] at h
    omega
  have hm := pair_mul_pair_bounds hp.support.signed hd ha hc ha' hn
  have hl := (pair_zero_iff_signed hp.support.signed ha hc).not.mp (by omega)
  have hpos : 1 ≤ pair c (signedCoroot d a) := by
    by_contra hf
    exact hm.1.not_gt (mul_neg_of_pos_of_neg (by omega) (by omega))
  have he : pair a (signedCoroot d c) = 3 := by nlinarith
  have he' : pair c (signedCoroot d a) = 1 := by rw [he] at hm;omega
  have hwc : w c = c-a := by rw [hw,he',one_smul]
  have hva : v a = a - (3:ℤ) • c := by rw [hv,he]
  let z : Module.End ℤ F.P := v*w
  have hz : Permutes p (k*g) z := hk.mul hg
  have hza : z a = -a+(3:ℤ) • c := by
    change v (w a) = _
    rw [hwa,map_neg,hva]
    abel
  have hzc : z c = -a+(2:ℤ) • c := by
    change v (w c) = _
    rw [hwc,map_sub,hvc,hva]
    abel
  refine ⟨_,_,hz.mul (hz.mul hz),?_,?_⟩
  · change z (z (z a)) = -a
    simp only [hza,hzc,map_add,map_neg,map_smul]
    abel
  change z (z (z c)) = -c
  simp only [hza,hzc,map_add,map_neg,map_smul]
  abel



omit [Algebra.FiniteType K A] in
theorem three_roots (ha : a ∈ d.signedRoots) (hb : b ∈ d.signedRoots)
    (hc : a+b ∈ d.signedRoots) :
    ∃ (g : G.Point K) (w : Module.End ℤ F.P), Permutes p g w ∧
      ((w a = -a ∧ w b = -b) ∨ (w a = -b ∧ w b = -a)) := by
  have h := pair_signedCoroot_self hp.support.signed hc
  rw [add_pair] at h
  by_cases h₁ : pair a (signedCoroot d (a+b)) = 1
  · obtain ⟨g,w,hg,_,hw⟩ := reflect hp hd hu hc
    have h₂ : pair b (signedCoroot d (a+b)) = 1 := by omega
    refine ⟨g,w,hg,Or.inr ⟨?_,?_⟩⟩
    · rw [hw,h₁,one_smul];abel
    rw [hw,h₂,one_smul];abel
  by_cases h₃ : pair a (signedCoroot d (a+b)) = 0 ∨ 2 < pair a (signedCoroot d (a+b))
  · obtain ⟨g,w,hg,h₄,h₅⟩ := two_roots hp hd hu ha hc h₃
    refine ⟨g,w,hg,Or.inl ⟨h₄,?_⟩⟩
    rwa [map_add,h₄,neg_add,add_right_inj] at h₅
  obtain ⟨g,w,hg,h₄,h₅⟩ := two_roots hp hd hu hb hc (by omega)
  refine ⟨g,w,hg,Or.inl ⟨?_,h₄⟩⟩
  rwa [map_add,h₄,neg_add,add_left_inj] at h₅

theorem opposite_bracket (ha : a ∈ d.signedRoots) (hb : b ∈ d.signedRoots)
    (hc : a+b ∈ d.signedRoots) :
    G.model.ad (rootVec p (-a) (d.signed_neg ha)) (rootVec p (-b) (d.signed_neg hb)) =
      bracketCoeff p hp a b • rootVec p (-(a+b)) (d.signed_neg hc) := by
  obtain ⟨g,w,hg,h⟩ := three_roots hp hd hu ha hb hc
  have hs : w (a + b) = -(a+b) := by
    rw [map_add,neg_add]
    rcases h with ⟨h₁,h₂⟩|⟨h₁,h₂⟩ <;> rw [h₁,h₂]
    exact add_comm _ _
  have ht := congrArg (localAd g) (ad_rootVec_eq_bracketCoeff p hp ha hb hc)
  rw [←localAd_ad,map_smul,hg.at_root hc (d.signed_neg hc) hs] at ht
  rcases h with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
  · rwa [hg.at_root ha (d.signed_neg ha) h₁,hg.at_root hb (d.signed_neg hb) h₂] at ht
  rwa [hg.at_root ha (d.signed_neg hb) h₁,hg.at_root hb (d.signed_neg ha) h₂,G.model.ad_symm] at ht

end Opposition

end
end PhaseTwo.ManuscriptDegrees
