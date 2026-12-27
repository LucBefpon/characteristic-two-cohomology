import FrobBridgeSpectrum

/-! The map on the spectrum and the one on the marked open agree
with restriction of the very same ambient operator. -/
namespace FrobBridge
open CategoryTheory TopologicalSpace PrimeSpectrum Char2Atlas QuotAtlas Space
open PhaseTwo.ManuscriptEmbedding (Extension)
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 720000

variable {K R S E Q : Type} [Field K] [CharP K 2] [CommRing R] [Algebra K R]
    [CommRing S] [Algebra K S] [Field E] [Algebra K E] [Algebra R E]
    [IsScalarTower K R E] [IsFractionRing R E] [Field Q] [Algebra K Q] [Algebra S Q]
    [IsScalarTower K S Q] [IsFractionRing S Q]
    {C : R →+ R} {D : E →+ E} {τ : Operator (Base.rings K R E) 1}
    (hv : ∀ W (s : Sec (Base.rings K R E) W) (x : W), (τ.app W s).val x = D (s.val x))

include hv in
theorem restrict_along (U : Set R) :
    Along (intoSpectrum K R E U)
      (sourceEquiv ((openId (Base.rings K R E) (zariski U)).transport τ))
      (baseEquiv K R E τ) := by
  apply (along_iff _ _ _).mpr
  intro W s
  apply sec_ext
  intro x
  exact (hv W s ⟨x.val.val,x.property⟩).trans
    ((openId (Base.rings K R E) (zariski U)).transport_values hv _
      ((intoSpectrum K R E U).app W s) x).symm

include hv in
theorem unbundle_along :
    Along (wholeIso K R E).inv (baseEquiv K R E τ)
      (sourceEquiv ((openId (Base.rings K R E) (zariski Set.univ)).transport τ)) := by
  apply (along_iff _ _ _).mpr
  intro W s
  apply sec_ext
  intro x
  exact ((openId (Base.rings K R E) (zariski Set.univ)).transport_values hv W s
    ⟨fullPoint x.val,x.property⟩).trans (hv _ ((wholeIso K R E).inv.app W s) x).symm

variable [IsDomain R] {B : S →+ S} {V : Set S} (he : Extension C D)

include hv he in
theorem open_from_affine {U : Set R} {σ : Operator (openRings K E U) 1}
    (hs : ∀ r, σ.app ⊤ (openCoord K E U r) = openCoord K E U (C r)) :
    Along (intoSpectrum K R E U) (sourceEquiv σ) (baseEquiv K R E τ) := by
  have eq : sourceEquiv σ =
      sourceEquiv ((openId (Base.rings K R E) (zariski U)).transport τ) :=
    source_unique E _ _ fun r => (hs r).trans (quotient_split (U := U) he hv r).symm
  rw [eq]
  exact restrict_along hv U

include hv he in
theorem toAmbient_along (p : R →ₐ[K] S) (hp : ∀ r, B (p r) = p (C r))
    {σ : Operator (openRings K Q V) 1}
    (hs : ∀ t, σ.app ⊤ (openCoord K Q V t) = openCoord K Q V (B t)) :
    Along (toAmbient E Q p V) (sourceEquiv σ) (baseEquiv K R E τ) :=
  (along_over p (U := Set.univ) (fun _ _ => full_mem _) hp
    (ψ := (openId (Base.rings K R E) (zariski Set.univ)).transport τ)
    (quotient_split he hv) hs).comp (restrict_along hv Set.univ)

include hv he in
theorem spectrumMap_along (p : R →ₐ[K] S) (hp : ∀ r, B (p r) = p (C r))
    {D' : Q →+ Q} {υ : Operator (Base.rings K S Q) 1}
    (hv' : ∀ W (s : Sec (Base.rings K S Q) W) (x : W), (υ.app W s).val x = D' (s.val x))
    (he' : Extension B D') :
    Along (spectrumMap E Q p) (baseEquiv K S Q υ) (baseEquiv K R E τ) :=
  (unbundle_along hv').comp (toAmbient_along hv he p hp (quotient_split he' hv'))

#print axioms restrict_along
#print axioms unbundle_along
#print axioms open_from_affine
#print axioms toAmbient_along
#print axioms spectrumMap_along

end
end FrobBridge
