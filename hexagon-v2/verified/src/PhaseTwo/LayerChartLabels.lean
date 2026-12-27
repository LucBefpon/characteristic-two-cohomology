import PhaseTwo.LayerChartGround
import PhaseTwo.LayerChartRank
import PhaseTwo.LayerSplitMarked

/-! # Orbit labels and multiplicities across different splitting charts -/

namespace PhaseTwo.LayerChart
noncomputable section
open CharTwo CharTwo.AffineGroup HeightKernel HeightField Isotypic IsotypicStar GaloisLayer FrobeniusAction
open scoped TensorProduct Classical
set_option autoImplicit false
set_option maxHeartbeats 620000
open GroundFiltration TensorProduct.AlgebraTensorModule
variable {K E L A M N : Type} [Field K] [CharP K 2] [Field E] [CharP E 2] [Algebra K E]
    [Field L] [CharP L 2] [Algebra E L] [Algebra K L] [IsScalarTower K E L] [IsAlgClosed L]
    [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
    [AddCommGroup M] [Module K M] [AddCommGroup N] [Module E N]
    {H : AffineGroup K A} {V : H.frobeniusTwist.Representation M}
    {W : (H.extendField E).frobeniusTwist.Representation N}
    {F : ((H.extendField E).extendField L).Flag} {d : F.Data}
    {ρ : (splitTorus E F.rank).Hom (H.extendField E).frobeniusTwist}
    {m : ℤ} {c : F.P → ℕ} {s : Split d W m c} {P Q : Submodule K M}
    {a : Decomposition V P Q} (redH : H.Reductive) (hs : UpperField.Matches F ρ)
variable {D O : Type} [Field D] [CharP D 2] [Algebra K D] [Algebra D L]
    [IsScalarTower K D L] [AddCommGroup O] [Module D O]
    {W' : (H.extendField D).frobeniusTwist.Representation O}
    {F' : ((H.extendField D).extendField L).Flag} {d' : F'.Data}
    {ρ' : (splitTorus D F'.rank).Hom (H.extendField D).frobeniusTwist}
    {c' : F'.P → ℕ} {s' : Split d' W' m c'}
    (hs' : UpperField.Matches F' ρ') {a' : Decomposition V P Q}
    (g : Grouped (baseIso (G := H) E redH.smooth) s a)
    (g' : Grouped (baseIso (G := H) D redH.smooth) s' a')
variable [Normal K E] [Normal K D] [Normal K L]

open LayerSplit

theorem label_image (v : a'.I) :
    CartanStar.compareWeights redH F F' '' labels g' v =
      labels g (compare redH hs hs' g g' v) := by
  ext μ
  constructor
  · rintro ⟨_,⟨j,rfl,hj⟩,rfl⟩
    exact ⟨compareSupport redH hs hs' g g' j,rfl,
      (compare_apply redH hs hs' g g' j).symm.trans (congrArg _ hj)⟩
  rintro ⟨i,rfl,hi⟩
  obtain ⟨j,rfl⟩ := (compareSupport redH hs hs' g g').surjective i
  rw [← compare_apply] at hi
  exact ⟨j.val,⟨j,rfl,(compare redH hs hs' g g').injective hi⟩,rfl⟩

variable {w w' : Pair V P Q}
    (p : Marked (baseIso (G := H) E redH.smooth) d w a m c)
    (q : Marked (baseIso (G := H) D redH.smooth) d' w' a' m c')

omit [Normal K E] [Normal K D] [Normal K L] in
include hs hs' p q in
theorem count (μ : F'.P) :
    c (CartanStar.compareWeights redH F F' μ) = c' μ :=
  (congrFun p.count.symm _).trans
    ((multiplicity redH hs hs' p.group q.group μ).trans (congrFun q.count _))

include hs hs' p q in
theorem space_and_labels (v : a'.I) :
    ∃! u : a.I, a.space u = a'.space v ∧
      CartanStar.compareWeights redH F F' '' labels q.group v = labels p.group u :=
  ⟨_,⟨compare_space redH hs hs' p.group q.group v,label_image redH hs hs' p.group q.group v⟩,
    fun _ h => (space_iff redH hs hs' p.group q.group _ _).mp h.1⟩
end
end PhaseTwo.LayerChart
