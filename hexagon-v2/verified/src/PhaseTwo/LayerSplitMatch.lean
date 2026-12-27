import PhaseTwo.LayerSplitStar

/-! # Matching a nonzero summand with its unique star orbit in another module -/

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

theorem hit {S : Set F.P} (h : p.atWeights S ≠ ⊥) :
    ∃ u : a.I, ∃ μ : F.P, μ ∈ S ∧ μ ∈ labels p.group u := by
  by_contra hn
  apply h
  apply eq_bot_iff.mpr
  intro x hx
  rw [Submodule.mem_bot]
  apply GaloisProjection.one_injective (K := K) (M := Piece P Q) E
  apply p.change.e.injective
  apply p.split.e.injective
  change p.split.e (p.change.e ((1:E) ⊗ₜ[K] x)) = p.split.e (p.change.e ((1:E) ⊗ₜ[K] 0))
  rw [TensorProduct.tmul_zero,map_zero,map_zero]
  funext ⟨i,k⟩
  exact (p.mem S x).mp hx i
    (fun hi => hn ⟨p.group.index i,i.val,hi,(mem_labels _ _ i).mpr rfl⟩) k

theorem label_unique {u y : a.I} (h : labels p.group u = labels p.group y) : u = y := by
  obtain ⟨μ,hμ⟩ := p.nonempty (redH := redH) u
  exact p.unique (redH := redH) hμ (h ▸ hμ)

variable [CharP L 2] [Algebra K L] [IsScalarTower K E L] [Normal K E] [Normal K L]
    (hs : UpperField.Matches F σ)
include hs

theorem match_orbit (u : a.I) (h : q.atWeights (labels p.group u) ≠ ⊥) :
    ∃! y : z.I, labels p.group u = labels q.group y := by
  obtain ⟨y,μ,hμ,hy⟩ := q.hit (redH := redH) h
  have he := p.same_labels (redH := redH) q hs hμ hy
  exact ⟨y,he,fun y' hy' => q.label_unique (redH := redH) (hy'.symm.trans he)⟩

theorem dichotomy (u : a.I) :
    q.atWeights (labels p.group u) = ⊥ ∨
      ∃! y : z.I, labels p.group u = labels q.group y ∧ q.atWeights (labels p.group u) = z.space y := by
  by_cases h : q.atWeights (labels p.group u) = ⊥
  · exact Or.inl h
  obtain ⟨y,he,hu⟩ := p.match_orbit (redH := redH) q hs u h
  exact Or.inr ⟨y,⟨he,by rw [he,q.space]⟩,fun _ h => hu _ h.1⟩

end Marked
end
end PhaseTwo.LayerSplit
