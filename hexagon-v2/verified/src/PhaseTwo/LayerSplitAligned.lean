import PhaseTwo.LayerSplitModels
import PhaseTwo.GroundSequenceLayers

/-! # Matching the split exact sequence to the actual filtrations and multiplicities -/

namespace PhaseTwo.LayerSplit
noncomputable section
open CharTwo CharTwo.AffineGroup HeightKernel HeightField GroundSequence Isotypic
open scoped TensorProduct Classical
set_option autoImplicit false
set_option maxHeartbeats 620000
open FrobeniusAction GaloisLayer
variable {K E A M N L : Type} [Field K] [Field E] [CharP K 2] [CharP E 2] [Algebra K E]
    [CommRing A] [Algebra K A] [Algebra.FiniteType K A] [AddCommGroup M] [Module K M]
    [AddCommGroup N] [Module K N] {H : AffineGroup K A} {redH : H.Reductive}
    [Field L] [Algebra E L] [IsAlgClosed L]
    {F : ((H.extendField E).extendField L).Flag} {d : F.Data}
    {σ : (splitTorus E F.rank).Hom (H.extendField E).frobeniusTwist}
    {V : H.frobeniusTwist.Representation M} {W : H.frobeniusTwist.Representation N}
    {m : ℤ} {c n t : F.P → ℕ}
    {P Q : Submodule K M} {P' Q' : Submodule K N} {f : M →ₗ[K] N}
    {hp : P.map f = P'} {hq : Q.map f = Q'} {e : SplitLayers V W hp hq}
    {a : Decomposition V P Q} {b : Decomposition V (LinearMap.ker f ⊓ P) (LinearMap.ker f ⊓ Q)}
    {z : Decomposition W P' Q'}

structure Aligned (redH : H.Reductive) (d : F.Data) (e : SplitLayers V W hp hq)
    (a : Decomposition V P Q) (b : Decomposition V (LinearMap.ker f ⊓ P) (LinearMap.ker f ⊓ Q))
    (z : Decomposition W P' Q') (m : ℤ) (c n t : F.P → ℕ) where
  src : Marked (baseIso (G := H) E redH.smooth) d e.source a m c
  ker : Marked (baseIso (G := H) E redH.smooth) d e.kernel b m n
  tgt : Marked (baseIso (G := H) E redH.smooth) d e.target z m t

namespace Aligned
variable (p : Aligned redH d e a b z m c n t) [CharP L 2] (hs : UpperField.Matches F σ)
include hs

theorem supported_sequence (S : Set F.P) :
    Compatible e.split (p.ker.atWeights S) (p.src.atWeights S) (p.tgt.atWeights S) :=
  weight e.split (redH.extendField E) hs p.ker.toPresentation p.src.toPresentation p.tgt.toPresentation S

theorem orbit_sequence (u : a.I) :
    Compatible e.split (p.ker.atWeights (labels p.src.group u))
      (a.space u) (p.tgt.atWeights (labels p.src.group u)) := by
  rw [← p.src.space u]
  exact p.supported_sequence hs _

theorem internal :
    (iSupIndep (fun u => p.ker.atWeights (labels p.src.group u)) ∧
      (⨆ u, p.ker.atWeights (labels p.src.group u)) = ⊤) ∧
    (iSupIndep (fun u => p.tgt.atWeights (labels p.src.group u)) ∧
      (⨆ u, p.tgt.atWeights (labels p.src.group u)) = ⊤) :=
  family (p.orbit_sequence hs) a.indep a.full

theorem kernel_orbit (u : b.I) :
    Compatible e.split (b.space u)
      (p.src.atWeights (labels p.ker.group u)) (p.tgt.atWeights (labels p.ker.group u)) := by
  rw [← p.ker.space u]
  exact p.supported_sequence hs _

theorem target_orbit (u : z.I) :
    Compatible e.split (p.ker.atWeights (labels p.tgt.group u))
      (p.src.atWeights (labels p.tgt.group u)) (z.space u) := by
  rw [← p.tgt.space u]
  exact p.supported_sequence hs _

end Aligned
end
end PhaseTwo.LayerSplit
