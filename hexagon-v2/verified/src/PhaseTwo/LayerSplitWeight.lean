import PhaseTwo.LayerSplitFamily
import PhaseTwo.LayerSplitOrbit

/-! # The restriction to any set of highest weights is split exact -/

namespace PhaseTwo.LayerSplit
noncomputable section
open CharTwo CharTwo.AffineGroup HeightKernel HeightField GroundSequence Isotypic
open scoped TensorProduct Classical
set_option autoImplicit false
set_option maxHeartbeats 620000
open GroundFiltration
variable {K E A B M N L : Type} [Field K] [Field E] [CharP E 2] [Algebra K E]
    [CommRing A] [Algebra K A] [CommRing B] [Algebra E B]
    [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
    {H : AffineGroup K A} {G : AffineGroup E B}
    {j : G.frobeniusTwist.Isomorphism (H.extendField E)}
    [Field L] [Algebra E L] [IsAlgClosed L] {F : (G.extendField L).Flag}
    {d : F.Data} {σ : (splitTorus E F.rank).Hom G.frobeniusTwist}
    {V : H.Representation M} {W : H.Representation N} {m : ℤ}
variable {D : Type} [AddCommGroup D] [Module K D] {Z : H.Representation D}
    {i : M →ₗ[K] N} {f : N →ₗ[K] D} (e : SplitExact V W Z i f)
    [Algebra.FiniteType E B] [CharP L 2] (red : G.Reductive) (hs : UpperField.Matches F σ)

include e red hs

theorem weight (p : Presentation j d V m) (q : Presentation j d W m)
    (r : Presentation j d Z m) (S : Set F.P) :
    Compatible e (p.atWeights S) (q.atWeights S) (r.atWeights S) :=
  ⟨p.stable S,q.stable S,r.stable S,
    p.natural q red hs e.inclusion S,q.natural r red hs e.projection S,
    q.natural p red hs e.retract_test S,r.natural q red hs e.lift_test S⟩

theorem weight_family {I : Type}
    (p : Presentation j d V m) (q : Presentation j d W m)
    (r : Presentation j d Z m) (S : I → Set F.P)
    (hi : iSupIndep (fun l => q.atWeights (S l))) (hf : (⨆ l, q.atWeights (S l)) = ⊤) :
    (iSupIndep (fun l => p.atWeights (S l)) ∧ (⨆ l, p.atWeights (S l)) = ⊤) ∧
    (iSupIndep (fun l => r.atWeights (S l)) ∧ (⨆ l, r.atWeights (S l)) = ⊤) :=
  family (fun l => weight e red hs p q r (S l)) hi hf
end
end PhaseTwo.LayerSplit
