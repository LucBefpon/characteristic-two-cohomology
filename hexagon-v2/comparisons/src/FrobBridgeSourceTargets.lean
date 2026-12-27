import FrobBridgeTargets
import QuotAtlasSplitting

/-! A single canonical operator on the actual quotient open is fixed
before any immersion, target, or choice of target function field. -/
namespace FrobBridge
open TopologicalSpace Char2Atlas QuotAtlas Space
open CharTwo CharTwo.AffineGroup CharTwo.OrbitOpen
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 950000
set_option synthInstance.maxHeartbeats 140000

variable {K A R : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] [CommRing R] [Algebra K R]
    {G : AffineGroup K A} {red : G.Reductive} {B : G.Flag} {d : B.Data}
    {X : G.AlgebraAction R} {C : R →+ R} {j : R →ₐ[K] A} {H : Further X}

def SourceAndTargets (red : G.Reductive) (d : B.Data) (X : G.AlgebraAction R)
    (j : R →ₐ[K] A) (C : R →+ R) (H : Further X) : Prop :=
  let U := charts j
  let W := zariski U
  ∃ (_ : IsDomain R) (hu : (W : Set (PrimeSpectrum R)).Nonempty),
    ∀ (Q : Type) [Field Q] [Algebra K Q] [Algebra R Q] [IsScalarTower K R Q] [IsFractionRing R Q],
      letI := Base.localRings K R Q
      let β := Base.action X Q
      ∃ (hs : β.Invariant ⊤ (W : Set (PrimeSpectrum R)))
        (σ : Operator (openRings K Q U) 1),
        Function.Bijective (openCoord K Q U) ∧
        (∀ r, σ.app ⊤ (openCoord K Q U r) = openCoord K Q U (C r)) ∧
        OpenSplitting d (β.onOpen hs) σ ∧
        Canonical d (translation (β.onOpen hs) (open_reps K Q U))
          (algebraMap K (Sec (openRings K Q U) ⊤)) (sourceEquiv σ) ∧
        (∀ Z, IsClosed Z → (β.onOpen hs).Invariant ⊤ Z → Stable (sourceEquiv σ) Z) ∧
        (∀ Z : IrreducibleCloseds W, Order.coheight Z = 1 →
          (β.onOpen hs).Invariant B.plus (Z : Set W) → Stable (sourceEquiv σ) (Z : Set W)) ∧
        Targets red d X j C H hu σ

theorem source_and_targets (q : QuotientSplitting red d X j C) (h : Embeddings red d X j C H) :
    SourceAndTargets red d X j C H := by
  let dom := h.choose
  let U := charts j
  let W := zariski U
  refine ⟨dom,q.1,?_⟩
  intro Q _ _ _ _ _
  let := Base.localRings K R Q
  let := W.isOpenEmbedding'.preirreducibleSpace
  obtain ⟨_,τ,hs,_,_,_,ho,⟨k,hk,hσ,_⟩,_⟩ := q.2 Q
  let σ := (openId (Base.rings K R Q) W).transport τ
  have he : ⇑k = ⇑(openCoord K Q U) := funext hk
  have hc (r : R) : σ.app ⊤ (openCoord K Q U r) = openCoord K Q U (C r) := by
    have e := hσ r
    rw [hk,hk] at e
    exact e
  exact ⟨hs,σ,he ▸ k.bijective,hc,ho,(canonical_iff (open_reps K Q U) _ σ).mpr ho.canonical,
    fun Z hz hi => (atlas_stable _ σ Z).mpr (ho.group Z hz hi),
    fun Z hz hi => (atlas_stable _ σ Z).mpr
      (ho.borel Z ((divisor_iff_coheight Z).mpr hz) hi),all_targets h q.1 σ hc⟩

#print axioms source_and_targets

end
end FrobBridge
