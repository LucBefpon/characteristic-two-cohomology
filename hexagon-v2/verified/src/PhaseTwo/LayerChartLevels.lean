import PhaseTwo.LayerChartCanonical
import PhaseTwo.LayerSplitJoint

/-! # Coherent change of chart for every height and degree, including absent weights -/

namespace PhaseTwo.LayerChart
noncomputable section
open CharTwo CharTwo.AffineGroup HeightKernel HeightField Isotypic IsotypicStar GaloisLayer FrobeniusAction
open scoped TensorProduct Classical
set_option autoImplicit false
set_option maxHeartbeats 620000
open LayerSplit
variable {K E D L A M : Type} [Field K] [CharP K 2] [Field E] [CharP E 2] [Algebra K E]
    [Field D] [CharP D 2] [Algebra K D]
    [Field L] [CharP L 2] [Algebra E L] [Algebra D L] [Algebra K L] [IsAlgClosed L]
    [IsScalarTower K E L] [IsScalarTower K D L] [Normal K E] [Normal K D] [Normal K L]
    [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
    [AddCommGroup M] [Module K M] {H : AffineGroup K A} {V : H.frobeniusTwist.Representation M}
    {F : ((H.extendField E).extendField L).Flag} {d : F.Data}
    {F' : ((H.extendField D).extendField L).Flag} {d' : F'.Data}
    {ρ : (splitTorus E F.rank).Hom (H.extendField E).frobeniusTwist}
    {ρ' : (splitTorus D F'.rank).Hom (H.extendField D).frobeniusTwist}
    (redH : H.Reductive) (hs : UpperField.Matches F ρ) (hs' : UpperField.Matches F' ρ')
    {R : ℕ → ℤ → Submodule K M} {U Y : Layers V R}
    {n : ℕ → F.P → ℕ} {t : ℕ → F'.P → ℕ}

/-- Presentations of all layers, with the prescribed degreewise multiplicities. -/
def Displays (redH : H.Reductive) (d : F.Data) (U : Layers V R) (n : ℕ → F.P → ℕ) : Prop :=
  ∀ q m, ∃ v : Pair V (R q (m-1)) (R q m),
    Nonempty (Marked (baseIso (G := H) E redH.smooth) d v (U q m) m (countAt d n q m))

include hs hs'

theorem levels (p : Displays redH d U n) (q : Displays redH d' Y t) :
    Nonempty (Reindex U Y) ∧
      ∀ k μ, n k (CartanStar.compareWeights redH F F' μ) = t k μ := by
  constructor
  · refine ⟨fun k m => ?_⟩
    exact identification redH hs hs' (p k m).choose_spec.some.group (q k m).choose_spec.some.group
  intro k μ
  have he := count redH hs hs' (p k (d'.height μ)).choose_spec.some (q k (d'.height μ)).choose_spec.some μ
  have hh : d.height (CartanStar.compareWeights redH F F' μ) = d'.height μ :=
    ((CartanStar.bridge H E D L).matching ((redH.extendField D).extendField L) F F').height d d' μ
  simpa [countAt,hh] using he
end
end PhaseTwo.LayerChart
