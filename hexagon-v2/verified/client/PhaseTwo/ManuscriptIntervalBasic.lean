import PhaseTwo.ManuscriptIntervalPrincipal

/-! # Corollary 9.4. A surjective étale chart on principal opens -/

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

variable [IsAlgClosed K] [Algebra.FiniteType K A] [Algebra.FiniteType K S]

theorem basic_extend (hf : Certificate f) (hj : BasicOpen K j) (u : U →ₐ[K] K) :
    ∃ (a : A) (d : S) (l : U →ₐ[K] Localization.Away d)
      (F : Localization.Away a →ₐ[K] Localization.Away d),
      l.comp j = loc K d ∧ F.comp (loc K a) = l.comp f ∧
      (∃ b : Localization.Away d →ₐ[K] K, b.comp l = u) ∧ Certificate F ∧
      (∀ w : Localization.Away a →ₐ[K] K, ∃ z : Localization.Away d →ₐ[K] K, z.comp F = w) := by
  let := hj.finite (inferInstance : Algebra.FiniteType K S)
  obtain ⟨a,ha,hl⟩ := open_image (hf.jet u)
  obtain ⟨d,l,he,hu,hr⟩ := hj.collapse (f a)
  let := loc_type K d
  let := loc_type K a
  have hu' : IsUnit ((l.comp f) a) := hu
  let F := awayLiftAlgHom (l.comp f) hu'
  have hF : F.comp (loc K a) = l.comp f := loc_eval hu'
  have hl' : Lifts l := by
    refine Lifts.ascend (g := l) ?_ hj.lifts
    rw [he]
    exact lifts_loc _ _
  have hc : Certificate F := by
    apply Lifts.certificate
    refine Lifts.ascend (g := F) ?_ (lifts_loc K a)
    rw [hF]
    exact Lifts.comp hl' hf.lifts
  refine ⟨a,d,l,F,he,hF,hr u ha,hc,?_⟩
  intro w
  obtain ⟨z,hz⟩ := hl (w.comp (loc K a)) ((loc_unit K a).map w).ne_zero
  have hz' : z (f a) ≠ 0 := by
    rw [← AlgHom.comp_apply,hz]
    exact ((loc_unit K a).map w).ne_zero
  obtain ⟨v',hv'⟩ := hr z hz'
  exact ⟨v',loc_ext (by rw [AlgHom.comp_assoc,hF,← AlgHom.comp_assoc,hv',hz])⟩
end
end PhaseTwo.ManuscriptInterval
