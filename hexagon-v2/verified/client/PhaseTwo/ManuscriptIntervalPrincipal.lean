import PhaseTwo.ManuscriptIntervalProduct

/-! # Corollary 9.4. Shrinking the same product source to one principal open -/

namespace PhaseTwo.ManuscriptInterval
noncomputable section
open CharTwo CharTwo.OrbitOpen PhaseTwo.Multiplicity PhaseTwo.Chart
open PhaseTwo.Etale PhaseTwo.EtaleNeighborhood
open CharTwo.ExtensionA204.IntegrationDischarge
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 85000

variable {K A B S T U V : Type} [Field K]
    [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    [CommRing S] [Algebra K S] [CommRing T] [Algebra K T]
    [CommRing U] [Algebra K U] [CommRing V] [Algebra K V]
    {p : A →ₐ[K] B} {q : S →ₐ[K] T} {r : U →ₐ[K] V}
    {f : A →ₐ[K] U} {g : B →ₐ[K] V} {j : S →ₐ[K] U} {k : T →ₐ[K] V}
    {x : B →ₐ[K] K} {y : T →ₐ[K] K} {v : V →ₐ[K] K}

theorem BasicOpen.finite (h : BasicOpen K j) :
    Algebra.FiniteType K S → Algebra.FiniteType K U := by
  induction h with
  | equiv e => exact fun _ => Algebra.FiniteType.of_surjective e.toAlgHom e.surjective
  | away d => exact fun _ => loc_type K d
  | comp _ _ a b => exact fun hs => a (b hs)

theorem BasicOpen.lifts (h : BasicOpen K j) : Etale.Lifts j := by
  induction h with
  | away d => exact lifts_loc _ _
  | comp _ _ a b => exact Lifts.comp a b
  | equiv e =>
    intro D E _ _ _ _ z hz hn a b he
    refine ⟨a.comp e.symm.toAlgHom,⟨?_,AlgHom.ext fun s => congrArg a (e.symm_apply_apply s)⟩,?_⟩
    · rw [← AlgHom.comp_assoc,he]
      exact AlgHom.ext fun t => congrArg b (e.apply_symm_apply t)
    rintro c ⟨_,hc⟩
    rw [← hc]
    exact AlgHom.ext fun t => congrArg c (e.apply_symm_apply t).symm

theorem BasicOpen.collapse (h : BasicOpen K j) (t : U) :
    ∃ (d : S) (l : U →ₐ[K] Localization.Away d),
      l.comp j = loc K d ∧ IsUnit (l t) ∧
      ∀ z : U →ₐ[K] K, z t ≠ 0 → ∃ v : Localization.Away d →ₐ[K] K, v.comp l = z := by
  induction h with
  | away d => exact principal t
  | equiv e =>
    let d := e.symm t
    let l := (loc K d).comp e.symm.toAlgHom
    refine ⟨d,l,AlgHom.ext fun s => congrArg (loc K d) (e.symm_apply_apply s),loc_unit K d,?_⟩
    intro z hz
    have hu : IsUnit ((z.comp e.toAlgHom) d) := by
      change IsUnit (z (e (e.symm t)))
      rw [e.apply_symm_apply]
      exact isUnit_iff_ne_zero.mpr hz
    refine ⟨awayLiftAlgHom _ hu,?_⟩
    rw [show l = _ from rfl,← AlgHom.comp_assoc,loc_eval]
    exact AlgHom.ext fun u => congrArg z (e.apply_symm_apply u)
  | @comp S U W _ _ _ _ _ _ a b _ _ ih ih' =>
    obtain ⟨s,k,hk,hu,h₁⟩ := ih t
    obtain ⟨d,l,hl,hv,h₂⟩ := ih' s
    let m := awayLiftAlgHom l hv
    have hm : m.comp (loc K s) = l := loc_eval _
    refine ⟨d,m.comp k,?_,hu.map m,?_⟩
    · rw [AlgHom.comp_assoc,← AlgHom.comp_assoc k,hk,← AlgHom.comp_assoc,hm,hl]
    intro z hz
    obtain ⟨v,h⟩ := h₁ z hz
    obtain ⟨w,hw⟩ := h₂ (v.comp (loc K s)) ((loc_unit K s).map v).ne_zero
    have hw' : w.comp m = v := loc_ext (by rw [AlgHom.comp_assoc,hm,hw])
    exact ⟨w,by rw [← AlgHom.comp_assoc,hw',h]⟩

end
end PhaseTwo.ManuscriptInterval
