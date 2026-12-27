import FrobBridgeIdentify
import FrobBridgeClosedAffine
import FrobBridgeAffineAlong

/-! A surjective restriction of coordinate rings identifies the
splitting on the quotient spectrum with the induced map on the
reduced closed subspace of the original spectrum. -/
namespace FrobBridge
open CategoryTheory TopologicalSpace PrimeSpectrum Char2Atlas QuotAtlas Space
open PhaseTwo.ManuscriptEmbedding (Extension)
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 890000

variable {K R S E Q : Type} [Field K] [CharP K 2] [CommRing R] [Algebra K R]
    [CommRing S] [Algebra K S] [IsDomain S] [Field E] [Algebra K E] [Algebra R E]
    [IsScalarTower K R E] [IsFractionRing R E] [Field Q] [Algebra K Q] [Algebra S Q]
    [IsScalarTower K S Q] [IsFractionRing S Q] {p : R →ₐ[K] S}

omit [IsDomain S] in
theorem spectrumMap_range (E Q : Type) [Field E] [Algebra K E] [Algebra R E]
    [IsScalarTower K R E] [IsFractionRing R E] [Field Q] [Algebra K Q] [Algebra S Q]
    [IsScalarTower K S Q] [IsFractionRing S Q] (hp : Function.Surjective p) :
    Set.range (spectrumMap E Q p).pt = zeroLocus (RingHom.ker p.toRingHom) :=
  (congrArg Set.range (spectrumMap_pt E Q p)).trans (range_comap_of_surjective _ _ hp)

theorem quotient_along (hp : Function.Surjective p) {τ : Operator (Base.rings K R E) 1}
    {σ : (spectrum K S Q).FromFrob}
    (h : Along (spectrumMap E Q p) σ (baseEquiv K R E τ)) :
    letI := Base.localRings K R E
    let Z := zeroLocus (RingHom.ker p.toRingHom)
    let hz : IsClosed Z := isClosed_zeroLocus _
    let r := base_reps K R E
    ∃ k : Preserves τ Z, ∃! e : spectrum K S Q ≅ Closed.space r hz,
      e.hom ≫ Closed.embed r hz = spectrumMap E Q p ∧ Along e.hom σ (Closed.induced r hz k) := by
  let := Base.localRings K R E
  exact Closed.identify_along (base_reps K R E) (isClosed_zeroLocus _)
    (f := spectrumMap E Q p) (spectrumMap_closed E Q hp).isEmbedding (spectrumMap_lifts E Q hp)
    (spectrumMap_range E Q hp) (spectrumMap_zeroLocus E Q hp) h

theorem affine_quotient [IsDomain R] (hp : Function.Surjective p)
    {C : R →+ R} {B : S →+ S} (hc : ∀ r, B (p r) = p (C r))
    {D : E →+ E} {D' : Q →+ Q} {τ : Operator (Base.rings K R E) 1}
    {υ : Operator (Base.rings K S Q) 1} (he : Extension C D) (he' : Extension B D')
    (hv : ∀ W (s : Sec (Base.rings K R E) W) (x : W), (τ.app W s).val x = D (s.val x))
    (hv' : ∀ W (s : Sec (Base.rings K S Q) W) (x : W), (υ.app W s).val x = D' (s.val x)) :
    letI := Base.localRings K R E
    let Z := zeroLocus (RingHom.ker p.toRingHom)
    let hz : IsClosed Z := isClosed_zeroLocus _
    let r := base_reps K R E
    Along (spectrumMap E Q p) (baseEquiv K S Q υ) (baseEquiv K R E τ) ∧
    ∃ k : Preserves τ Z, ∃! e : spectrum K S Q ≅ Closed.space r hz,
      e.hom ≫ Closed.embed r hz = spectrumMap E Q p ∧
      Along e.hom (baseEquiv K S Q υ) (Closed.induced r hz k) := by
  have ha := spectrumMap_along hv he p hc hv' he'
  exact ⟨ha,quotient_along hp ha⟩

#print axioms spectrumMap_range
#print axioms quotient_along
#print axioms affine_quotient

end
end FrobBridge
