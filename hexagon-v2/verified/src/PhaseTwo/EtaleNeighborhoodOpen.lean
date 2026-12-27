import PhaseTwo.EtaleNeighborhoodSpectrum

/-! # Zariski openness on full prime spectra -/

namespace PhaseTwo.EtaleNeighborhood
noncomputable section
open CharTwo CharTwo.OrbitOpen
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 650000


open PrimeSpectrum PhaseTwo.Etale PhaseTwo.Chart
variable {K R S T : Type} [Field K] [CommRing R] [CommRing S] [CommRing T]
    [Algebra K R] [Algebra K S] [Algebra K T] {f : R →ₐ[K] S} {u : S →ₐ[K] K}

variable [IsAlgClosed K] [Algebra.FiniteType K R] [Algebra.FiniteType K S]

theorem open_range (h : Certificate f) :
    IsOpen (Set.range (comap f.toRingHom)) := by
  apply isTopologicalBasis_basic_opens.isOpen_iff.mpr
  rintro _ ⟨q,rfl⟩
  obtain ⟨Q,hQ,hq⟩ := Ideal.exists_le_maximal _ q.isPrime.ne_top
  obtain ⟨u,hu⟩ := Vertex.maximal_character K Q
  obtain ⟨a,g,ha,he,_,hg⟩ := cover h u
  refine ⟨_,⟨a,rfl⟩,(mem_basicOpen _ _).mpr ?_,?_⟩
  · exact fun hm => ha (show f a ∈ RingHom.ker u by rw [hu]; exact hq hm)
  intro p hp
  obtain ⟨p',rfl⟩ := (show p ∈ Set.range (comap (loc K a).toRingHom) by
    rw [show (loc K a).toRingHom = algebraMap R (Localization.Away a) from rfl,
      localization_away_comap_range (Localization.Away a) a]
    exact hp)
  obtain ⟨q',rfl⟩ := fppf_spectrum hg p'
  refine ⟨comap (loc K (f a)).toRingHom q',?_⟩
  change comap ((loc K (f a)).comp f).toRingHom q' = comap (g.comp (loc K a)).toRingHom q'
  rw [he]

theorem isOpenMap (h : Certificate f) : IsOpenMap (comap f.toRingHom) := by
  apply isTopologicalBasis_basic_opens.isOpenMap_iff.mpr
  rintro _ ⟨b,rfl⟩
  let := loc_type K b
  change IsOpen (comap f.toRingHom '' (basicOpen b : Set (PrimeSpectrum S)))
  rw [← localization_away_comap_range (Localization.Away b) b,← Set.range_comp]
  exact open_range ((certificate_loc K b).comp h)

theorem isQuotientMap (h : Certificate f) (hf : Fppf f.toRingHom) :
    Topology.IsQuotientMap (comap f.toRingHom) :=
  (isOpenMap h).isQuotientMap (continuous_comap _) (fppf_spectrum hf)


end
end PhaseTwo.EtaleNeighborhood
