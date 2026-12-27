import PhaseTwo.LayerSplitMatch

/-! # Exact matching of the three star-orbit decompositions -/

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
namespace Aligned
variable {z : Decomposition W P' Q'} (p : Aligned redH d e a b z m c n t)
    [CharP L 2] [Algebra K L] [IsScalarTower K E L] [Normal K E] [Normal K L]
    (hs : UpperField.Matches F σ)
include hs

theorem kernel_to_source (v : b.I) :
    ∃! u : a.I, labels p.ker.group v = labels p.src.group u := by
  apply p.ker.match_orbit (redH := redH) p.src hs
  intro h
  apply b.nonzero v
  rw [← (p.kernel_orbit hs v).left_image,h,Submodule.map_bot]

theorem target_to_source (y : z.I) :
    ∃! u : a.I, labels p.tgt.group y = labels p.src.group u := by
  apply p.tgt.match_orbit (redH := redH) p.src hs
  intro h
  apply z.nonzero y
  rw [← (p.target_orbit hs y).right_image,h,Submodule.map_bot]

theorem kernel_of (u : a.I) :
    (a.space u).comap (pieceIn P Q (LinearMap.ker f)) = ⊥ ∨
      ∃! v : b.I, labels p.src.group u = labels p.ker.group v ∧
        (a.space u).comap (pieceIn P Q (LinearMap.ker f)) = b.space v := by
  rw [(p.orbit_sequence hs u).left_preimage]
  exact p.src.dichotomy (redH := redH) p.ker hs u

theorem target_of (u : a.I) :
    (a.space u).map (pieceOut hp hq) = ⊥ ∨
      ∃! y : z.I, labels p.src.group u = labels p.tgt.group y ∧
        (a.space u).map (pieceOut hp hq) = z.space y := by
  rw [(p.orbit_sequence hs u).right_image]
  exact p.src.dichotomy (redH := redH) p.tgt hs u

end Aligned
end
end PhaseTwo.LayerSplit
