import RealizationCurves
import CharTwo.LocalTorusNormal
import PhaseTwo.ManuscriptEarlyFormsRootAd

/-! # Detecting a weight from a single contracted point in a torus overgroup -/
noncomputable section
namespace PhaseTwo.Manuscript.Forms.Construction
open CharTwo CharTwo.AffineGroup CharTwo.Lattice CharTwo.Symbol Polynomial Point
set_option autoImplicit false
set_option maxHeartbeats 750000

variable {L B : Type} [Field L] [Infinite L] [CommRing B] [Algebra L B]
  {H : AffineGroup L B} {r : ℕ} {T : H.Torus r} {η : Lattice r}
  {J : Subgroup (H.Point L)} {x : H.Point L}

theorem contracting_vector (ht : T.τ.range ≤ J) (hx : x ∈ J)
    (hr : x ∈ T.rising η) (hn : x ≠ 1) :
    ∃ v ∈ subgroupLie J, v ∈ subgroupLie (T.rising η) ∧ v ≠ 0 := by
  classical
  let U := J ⊓ T.rising η
  let f (c : L) := if hc : c = 0 then (1 : H.Point L) else T.flow η (Units.mk0 c hc) x
  have h0 : f 0 = 1 := by unfold f;rw [dite_eq_left rfl]
  have he (z : Lˣ) : f (z : L) = T.flow η z x := by
    unfold f
    rw [dite_eq_right z.ne_zero,show Units.mk0 (z : L) z.ne_zero = z from Units.ext rfl]
  have hm (t : L) : f t ∈ U := by
    by_cases hz : t = 0
    · rw [hz,h0];exact U.one_mem
    let z := Units.mk0 t hz
    have hu : T.τ (cocharacter η z) ∈ T.τ.range := ⟨_,rfl⟩
    change f (z : L) ∈ _
    rw [he,T.flow_eq]
    exact ⟨J.mul_mem (J.mul_mem (ht hu) hx) (J.inv_mem (ht hu)),T.rising_normal η _ hu _ hr⟩
  have reg (b : B) : ∃ p : L[X], ∀ t, p.eval t = (f t).eval b := by
    obtain ⟨p,hp,ep⟩ := (show T.Collapses η x from hr) b
    refine ⟨p,fun t => ?_⟩
    by_cases hz : t = 0
    · rw [hz,h0,hp,Point.one_eval,Algebra.algebraMap_self_apply]
    exact (ep (Units.mk0 t hz)).trans (congrArg (fun y : H.Point L => y.eval b) (he _).symm)
  obtain ⟨P,hP⟩ := polynomialPoint f reg
  have h1 : f 1 = x := (he 1).trans (T.flow_one η x)
  obtain ⟨v,hv,hne⟩ := tangent_of_curve (J := U) ((hP 0).trans h0)
    (fun t => by rw [hP];exact hm t) (by rw [hP,h1];exact hn)
  exact ⟨v,Hull.lie_le inf_le_left hv,Hull.lie_le inf_le_right hv,hne⟩

theorem detects_contraction {v : H.lie} (hv : v ∈ subgroupLie (T.rising η)) (hn : v ≠ 0) :
    ∃ (i : Lattice r) (a : B), Lattice.pair i η < 0 ∧
      a ∈ T.testWeights.eig H.diagonal i ∧ H.jetCovector a v ≠ 0 := by
  by_contra! h
  apply hn
  apply Subtype.ext
  apply Dual.ext
  intro a
  change v.val.lin a = 0
  let s := T.diagonal_split
  rw [← s.sum_proj a,map_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  rcases lt_or_ge (Lattice.pair i η) 0 with hp|hp
  · exact h i _ hp (s.weight_proj i a)
  have he := hv (s.proj i a - algebraMap L B (H.ε (s.proj i a))) (by
    intro y hy
    rw [map_sub,AlgHom.commutes,Algebra.algebraMap_self_apply,
      T.rising_test.mp hy _ _ (s.weight_proj i a) hp,sub_self])
  rwa [map_sub,primitive_scalar,sub_zero] at he

theorem contracting_weight [Algebra.FiniteType L B] (ht : T.τ.range ≤ J) (hx : x ∈ J)
    (hr : x ∈ T.rising η) (hn : x ≠ 1) :
    ∃ (i : Lattice r) (v : H.lie), 0 < Lattice.pair i η ∧
      v ∈ subgroupLie J ∧ v ≠ 0 ∧ T.Weight i v := by
  obtain ⟨v,hv,hrv,hnv⟩ := contracting_vector ht hx hr hn
  obtain ⟨i,a,hi,ha,hz⟩ := detects_contraction hrv hnv
  let := finiteLie H
  have reg : Flag.RegularCoefficients H.localAction := by
    intro f w
    obtain ⟨b,rfl⟩ := jetSurjective H f
    exact ⟨ad_function w b,ad_function_eval w b⟩
  let s := T.split_regular reg
  have he (t) : H.jetCovector a (H.localAction (T.τ t) v) =
      (character (-i) t : L) * H.jetCovector a v := by
    change v.val.lin (H.diagonal (T.τ t)⁻¹ a) = _
    rw [← map_inv,T.test_eig_iff.mp ha,map_smul,character_inv,character_neg]
    rfl
  have hp : H.jetCovector a (s.proj (-i) v) = H.jetCovector a v := by
    rw [← T.extract_value s]
    simp only [he,extract_self]
  exact ⟨-i,_,by rw [neg_pair];omega,
    s.proj_mem (S := subgroupLie J) (fun _ hg _ hy => subgroupLie_ad hy (ht hg)) hv (-i),
    fun h => hz (by rw [← hp,h,map_zero]),T.test_eig_iff.mp (s.weight_proj _ v)⟩

#print axioms contracting_vector
#print axioms contracting_weight
end PhaseTwo.Manuscript.Forms.Construction
