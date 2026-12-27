import PhaseTwo.LayerSplitAligned
import PhaseTwo.IsotypicStarTransport

/-! # The exact label sets of the ground pieces under the Galois star action -/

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
open IsotypicStar
namespace Marked
variable {w : Pair V P Q} {v : Pair W P' Q'} {z : Decomposition W P' Q'}
    (p : Marked (baseIso (G := H) E redH.smooth) d w a m c)
    (q : Marked (baseIso (G := H) E redH.smooth) d v z m t)

theorem unique {u v : a.I} {μ : F.P}
    (hu : μ ∈ labels p.group u) (hv : μ ∈ labels p.group v) : u = v := by
  obtain ⟨i,rfl,hi⟩ := hu
  exact hi.symm.trans ((mem_labels p.group v i).mp hv)

theorem nonempty (u : a.I) : (labels p.group u).Nonempty := by
  obtain ⟨i,rfl⟩ := p.group.onto u
  exact ⟨_,(mem_labels _ _ i).mpr rfl⟩

variable [CharP L 2] [Algebra K L] [IsScalarTower K E L] [Normal K E] [Normal K L]
    (hs : UpperField.Matches F σ)
include hs

theorem star_labels {u : a.I} {μ : F.P} (h : μ ∈ labels p.group u) :
    labels p.group u = Set.range (fun τ : L ≃ₐ[K] L => CartanStar.based redH F τ μ) := by
  obtain ⟨i,rfl,rfl⟩ := h
  ext b
  constructor
  · rintro ⟨l,rfl,hl⟩
    exact (index_iff redH hs p.group i l).mp hl.symm
  rintro ⟨τ,rfl⟩
  let ρ := τ.restrictNormal E
  refine ⟨p.group.action ρ i,?_,(p.group.orbit _ _).mpr ⟨ρ,rfl⟩⟩
  exact star redH hs p.group (fun b => (τ.restrictNormal_commutes E b).symm) i

theorem same_labels {u : a.I} {y : z.I} {μ : F.P}
    (hu : μ ∈ labels p.group u) (hy : μ ∈ labels q.group y) :
    labels p.group u = labels q.group y :=
  (p.star_labels (redH := redH) hs hu).trans (q.star_labels (redH := redH) hs hy).symm

end Marked
end
end PhaseTwo.LayerSplit
