import FrobBridgeSourceTargets
import FrobBridgeAffineAlong

/-! Extract the operators already furnished by the base and open
theorems, with a single name for each across all comparison squares.
The proofs of the existential predicates play no role in the choice. -/
namespace FrobBridge
open TopologicalSpace Char2Atlas QuotAtlas Space
open CharTwo CharTwo.AffineGroup CharTwo.OrbitOpen
open PhaseTwo.ManuscriptEmbedding (Extension RationalCanonical)
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 950000
set_option synthInstance.maxHeartbeats 130000

variable {K A R : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] [CommRing R] [Algebra K R]
    {G : AffineGroup K A} {red : G.Reductive} {B : G.Flag} {d : B.Data}
    {X : G.AlgebraAction R} {C : R →+ R} {j : R →ₐ[K] A} {H : Further X}
    (b : Base.Splits d X C) (h : SourceAndTargets red d X j C H)
    (E : Type) [Field E] [Algebra K E] [Algebra R E] [IsScalarTower K R E] [IsFractionRing R E]

def onSpec : Operator (Base.rings K R E) 1 :=
  (b E).choose_spec.2.2.choose

omit [CharP K 2] [Algebra.FiniteType K A] in
theorem onSpec_spec :
    letI := Base.localRings K R E
    ∃ D : E →+ E, Extension C D ∧ RationalCanonical d X D ∧
      Compatible d C D (onSpec b E) Base.self (Base.action X E) (onSpec b E) :=
  ⟨(b E).choose,(b E).choose_spec.1,(b E).choose_spec.2.1,(b E).choose_spec.2.2.choose_spec⟩

omit [Algebra.FiniteType K A] in
theorem onSpec_splits [IsDomain R] :
    letI := Base.localRings K R E
    let α := Base.action X E
    let σ := baseEquiv K R E (onSpec b E)
    Canonical d (translation α (base_reps K R E))
      (algebraMap K (Sec (Base.rings K R E) ⊤)) σ ∧
    (∀ Z, IsClosed Z → α.Invariant ⊤ Z → Stable σ Z) ∧
    (∀ Z : IrreducibleCloseds (PrimeSpectrum R), Order.coheight Z = 1 →
      α.Invariant B.plus (Z : Set (PrimeSpectrum R)) → Stable σ (Z : Set (PrimeSpectrum R))) := by
  let := Base.localRings K R E
  obtain ⟨_,_,_,hc⟩ := onSpec_spec b E
  exact ⟨(canonical_iff (base_reps K R E) _ _).mpr hc.canonical,
    fun Z hz hi => hc.group Z hz hi,
    fun Z hz hi => hc.borel Z ((divisor_iff_coheight Z).mpr hz) hi⟩

def onSource : Operator (openRings K E (charts j)) 1 :=
  (h.choose_spec.choose_spec E).choose_spec.choose

theorem onSource_coords (r : R) :
    (onSource h E).app ⊤ (openCoord K E (charts j) r) = openCoord K E (charts j) (C r) :=
  (h.choose_spec.choose_spec E).choose_spec.choose_spec.2.1 r

theorem onSource_spec :
    letI := h.choose
    letI := Base.localRings K R E
    let U := charts j
    let W := zariski U
    let β := Base.action X E
    let σ := onSource h E
    ∃ hs : β.Invariant ⊤ (W : Set (PrimeSpectrum R)),
      Function.Bijective (openCoord K E U) ∧
      (∀ r, σ.app ⊤ (openCoord K E U r) = openCoord K E U (C r)) ∧
      OpenSplitting d (β.onOpen hs) σ ∧
      Canonical d (translation (β.onOpen hs) (open_reps K E U))
        (algebraMap K (Sec (openRings K E U) ⊤)) (sourceEquiv σ) ∧
      (∀ Z, IsClosed Z → (β.onOpen hs).Invariant ⊤ Z → Stable (sourceEquiv σ) Z) ∧
      (∀ Z : IrreducibleCloseds W, Order.coheight Z = 1 →
        (β.onOpen hs).Invariant B.plus (Z : Set W) → Stable (sourceEquiv σ) (Z : Set W)) ∧
      Targets red d X j C H h.choose_spec.choose σ :=
  ⟨(h.choose_spec.choose_spec E).choose,(h.choose_spec.choose_spec E).choose_spec.choose_spec⟩

theorem onSource_unique (φ : (source K E (charts j)).FromFrob)
    (hc : ∀ r, sectionsOf φ ⊤ (openCoord K E (charts j) r) =
      openCoord K E (charts j) (C r)) : φ = sourceEquiv (onSource h E) :=
  letI := h.choose
  source_unique E _ _ fun r => (hc r).trans (onSource_coords h E r).symm

theorem onSource_restrict :
    Along (intoSpectrum K R E (charts j)) (sourceEquiv (onSource h E))
      (baseEquiv K R E (onSpec b E)) := by
  let := h.choose
  let := Base.localRings K R E
  obtain ⟨_,he,_,hc⟩ := onSpec_spec b E
  exact open_from_affine hc.values he (onSource_coords h E)

#print axioms onSpec_spec
#print axioms onSpec_splits
#print axioms onSource_coords
#print axioms onSource_spec
#print axioms onSource_unique
#print axioms onSource_restrict

end
end FrobBridge
