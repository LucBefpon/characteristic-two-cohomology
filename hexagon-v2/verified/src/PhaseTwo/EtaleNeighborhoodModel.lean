import PhaseTwo.EtaleNeighborhoodPrincipal

/-! # Comparison of the marked étale model and a global presentation on opens -/

namespace PhaseTwo.EtaleNeighborhood
noncomputable section
open CharTwo CharTwo.OrbitOpen
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 650000


open PhaseTwo.Multiplicity PhaseTwo.Etale PhaseTwo.Chart
open CharTwo.ExtensionA204.IntegrationDischarge
variable {K R S T : Type} [Field K] [CommRing R] [CommRing S] [CommRing T]
    [Algebra K R] [Algebra K S] [Algebra K T] {f : R →ₐ[K] S} {u : S →ₐ[K] K}

variable [Algebra.FiniteType K R] [Algebra.FiniteType K S]
    {x : R →ₐ[K] K} {y : S →ₐ[K] K}

theorem scheme_model [CharP K 2] [IsAlgClosed K]
    (h : EtaleModelAt x y) : SchemeModelAt x y := by
  obtain ⟨b,u,φ,hy,hx,hφ⟩ := h
  let := loc_type K b
  obtain ⟨a,ha,hl⟩ := open_image (hφ.jet u)
  obtain ⟨d,l,he,hu,hr⟩ := principal (K := K) (φ a)
  obtain ⟨v,hv⟩ := hr u ha
  let := loc_type K d
  let := loc_type K a
  let := v.toRingHom.domain_nontrivial
  have hu' : IsUnit ((l.comp φ) a) := hu
  let g := awayLiftAlgHom (l.comp φ) hu'
  have hg : g.comp (loc K a) = l.comp φ := loc_eval hu'
  have hl' : Lifts l := by
    refine Lifts.ascend (g := l) ?_ (lifts_loc K b)
    rw [he]
    exact lifts_loc _ _
  have hc : Certificate g := by
    apply Lifts.certificate
    refine Lifts.ascend (g := g) ?_ (lifts_loc K a)
    rw [hg]
    exact Lifts.comp hl' hφ.lifts
  have hmark : v.comp (loc K d) = y := by rw [← he,← AlgHom.comp_assoc,hv,hy]
  refine ⟨a,d,v,g,?_,?_,hmark,?_,hc,fppf hc ?_,jacobian hc⟩
  · rw [← hx]
    exact ha
  · rw [← hmark]
    exact ((loc_unit K d).map v).ne_zero
  · rw [AlgHom.comp_assoc,hg,← AlgHom.comp_assoc,hv,hx]
  intro w
  obtain ⟨z,hz⟩ := hl (w.comp (loc K a)) ((loc_unit K a).map w).ne_zero
  have hz' : z (φ a) ≠ 0 := by
    rw [← AlgHom.comp_apply,hz]
    exact ((loc_unit K a).map w).ne_zero
  obtain ⟨v',hv'⟩ := hr z hz'
  exact ⟨v',loc_ext (by rw [AlgHom.comp_assoc,hg,← AlgHom.comp_assoc,hv',hz])⟩

theorem SchemeModelAt.etale (h : SchemeModelAt x y) : EtaleModelAt x y := by
  obtain ⟨a,d,v,g,_,_,hy,hx,hc,_⟩ := h
  let := loc_type K d
  let := loc_type K a
  exact ⟨d,v,g.comp (loc K a),hy,by rw [← AlgHom.comp_assoc,hx],
    hc.comp (certificate_loc K a)⟩

theorem scheme_iff [CharP K 2] [IsAlgClosed K] :
    SchemeModelAt x y ↔ ModelAt x y :=
  ⟨fun h => h.etale.model,fun h => scheme_model h.etale⟩


end
end PhaseTwo.EtaleNeighborhood
