import FrobBridgeOperators
import FrobBridgeQuotient
import FrobBridgeSquares

/-! The original coordinate restriction realizes the marked open inside
the reduced affine closure. The operators here are exactly those named
by onSource_spec (all embeddings) and onSpec_splits (all supports). -/
namespace FrobBridge
open CategoryTheory TopologicalSpace PrimeSpectrum Char2Atlas QuotAtlas Space
open CharTwo CharTwo.AffineGroup CharTwo.OrbitOpen
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 980000
set_option synthInstance.maxHeartbeats 140000

variable {K A R S : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] [CommRing R] [Algebra K R] [CommRing S] [Algebra K S]
    {G : AffineGroup K A} {red : G.Reductive} {F : G.Flag} {d : F.Data}
    {X : G.AlgebraAction R} {Y : G.AlgebraAction S} {C : R →+ R} {B : S →+ S}
    {j : S →ₐ[K] A} {H : Further Y}

def Attached (p : R →ₐ[K] S) (b : Base.Splits d X C) (c : Base.Splits d Y B)
    (h : SourceAndTargets red d Y j B H) : Prop :=
  ∀ (E Q : Type) [Field E] [Algebra K E] [Algebra R E] [IsScalarTower K R E] [IsFractionRing R E]
    [Field Q] [Algebra K Q] [Algebra S Q] [IsScalarTower K S Q] [IsFractionRing S Q],
    letI := Base.localRings K R E
    let U := charts j
    let Z := zeroLocus (RingHom.ker p.toRingHom)
    let hz : IsClosed Z := isClosed_zeroLocus _
    let r := base_reps K R E
    let τ := onSpec b E
    let φ := baseEquiv K R E τ
    let υ := baseEquiv K S Q (onSpec c Q)
    let σ := sourceEquiv (onSource h Q)
    (intoSpectrum K S Q U ≫ spectrumMap E Q p = toAmbient E Q p U) ∧
    Along (intoSpectrum K S Q U) σ υ ∧ Along (spectrumMap E Q p) υ φ ∧
    Along (toAmbient E Q p U) σ φ ∧ Stable φ Z ∧
    ∃ k : Preserves τ Z, ∃! e : spectrum K S Q ≅ Closed.space r hz,
      e.hom ≫ Closed.embed r hz = spectrumMap E Q p ∧
      Along e.hom υ (Closed.induced r hz k)

theorem attach [IsDomain R] {p : R →ₐ[K] S} (hp : Function.Surjective p)
    (hc : ∀ r, B (p r) = p (C r)) (b : Base.Splits d X C) (c : Base.Splits d Y B)
    (h : SourceAndTargets red d Y j B H) : Attached p b c h := by
  intro E Q _ _ _ _ _ _ _ _ _ _
  let := h.choose
  let := Base.localRings K R E
  let := Base.localRings K S Q
  obtain ⟨_,he,_,ht⟩ := onSpec_spec b E
  obtain ⟨_,he',_,hu⟩ := onSpec_spec c Q
  obtain ⟨ha,k,hi⟩ := affine_quotient hp hc he he' ht.values hu.values
  exact ⟨open_square E Q p _,onSource_restrict c h Q,ha,
    toAmbient_along ht.values he p hc (onSource_coords h Q),
    (atlas_stable (base_reps K R E) (onSpec b E) _).mpr k,k,hi⟩

#print axioms attach

end
end FrobBridge
