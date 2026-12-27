import PhaseTwo.ManuscriptIntervalBasic

/-! # Corollary 9.4. Keeping the pullback when shrinking the two ambient opens -/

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

theorem cancel_quotient (hq : Function.Surjective q) {b c : T →ₐ[K] U}
    (h : b.comp q = c.comp q) : b = c := by
  apply AlgHom.ext
  intro t
  obtain ⟨s,rfl⟩ := hq t
  exact DFunLike.congr_fun h s

theorem restrict_unique (hq : Function.Surjective q) {d : S}
    {b c : Localization.Away (q d) →ₐ[K] U}
    (h : b.comp (restrictOpen q d) = c.comp (restrictOpen q d)) : b = c := by
  apply loc_ext
  apply cancel_quotient hq
  rw [AlgHom.comp_assoc,← restrictOpen_loc,← AlgHom.comp_assoc,h,AlgHom.comp_assoc,
    restrictOpen_loc,AlgHom.comp_assoc]

theorem extend_restrict {d : S} (b : Localization.Away d →ₐ[K] U) (c : T →ₐ[K] U)
    (hc : c.comp q = b.comp (loc K d)) :
    ∃ ψ : Localization.Away (q d) →ₐ[K] U, ψ.comp (restrictOpen q d) = b ∧
        ψ.comp (loc K (q d)) = c := by
  have hu : IsUnit (c (q d)) := by
    rw [← AlgHom.comp_apply,hc]
    exact (loc_unit K d).map b
  refine ⟨awayLiftAlgHom c hu,?_,loc_eval _⟩
  apply loc_ext
  rw [AlgHom.comp_assoc,restrictOpen_loc,← AlgHom.comp_assoc,loc_eval,hc]

theorem restrict_cartesian {a : A} {d : S} {l : U →ₐ[K] Localization.Away d}
    {F : Localization.Away a →ₐ[K] Localization.Away d}
    (hp : Function.Surjective p) (hq : Function.Surjective q)
    (h₁ : Cartesian f p g r) (h₂ : Cartesian j q k r)
    (hl : l.comp j = loc K d) (hF : F.comp (loc K a) = l.comp f) :
    ∃ H : Localization.Away (p a) →ₐ[K] Localization.Away (q d),
      Cartesian F (restrictOpen p a) H (restrictOpen q d) := by
  let Q := restrictOpen q d
  have hc : (loc K (q d)).comp q = (Q.comp l).comp j := by
    rw [AlgHom.comp_assoc,hl]
    exact (restrictOpen_loc q d).symm
  obtain ⟨w,⟨_,hw⟩,_⟩ := h₂.lift _ _ hc
  have he : (w.comp g).comp p = (Q.comp F).comp (loc K a) := by
    rw [AlgHom.comp_assoc,h₁.square,← AlgHom.comp_assoc,hw,AlgHom.comp_assoc Q F,hF]
    rfl
  obtain ⟨H,hH,_⟩ := extend_restrict _ _ he
  refine ⟨H,hH,?_⟩
  intro W _ _ u b hu
  have hlift : (u.comp (loc K (p a))).comp p = (b.comp l).comp f := by
    rw [AlgHom.comp_assoc,← restrictOpen_loc,← AlgHom.comp_assoc,hu,AlgHom.comp_assoc,
      hF,AlgHom.comp_assoc]
  obtain ⟨z,⟨_,hz⟩,_⟩ := h₁.lift _ _ hlift
  have hz' : (z.comp k).comp q = b.comp (loc K d) := by
    rw [AlgHom.comp_assoc,h₂.square,← AlgHom.comp_assoc,hz,AlgHom.comp_assoc,hl]
  obtain ⟨ψ,hψ,_⟩ := extend_restrict _ _ hz'
  refine ⟨ψ,⟨?_,hψ⟩,fun _ h => restrict_unique hq (h.2.trans hψ.symm)⟩
  apply restrict_unique hp
  change ψ.comp Q = b at hψ
  rw [AlgHom.comp_assoc,hH,← AlgHom.comp_assoc,hψ,hu]

end
end PhaseTwo.ManuscriptInterval
