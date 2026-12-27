import PhaseTwo.LayerChartLabels
import PhaseTwo.LayerChartProjection
import PhaseTwo.LayerChartReindex

/-! # The chart change preserves rational projections and every intermediate cut -/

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

def identification : Identification a a' where
  e := compare redH hs hs' g g'
  space := compare_space redH hs hs' g g'

theorem compare_proj (v : a'.I) :
    proj a (compare redH hs hs' g g' v) = proj a' v :=
  (identification redH hs hs' g g').projection v

theorem compare_cut (S : Finset a'.I) :
    a.cut (S.map (compare redH hs hs' g g').toEmbedding) = a'.cut S :=
  (identification redH hs hs' g g').cut S

variable {D' O' : Type} [Field D'] [CharP D' 2] [Algebra K D'] [Algebra D' L]
    [IsScalarTower K D' L] [Normal K D'] [AddCommGroup O'] [Module D' O']
    {W'' : (H.extendField D').frobeniusTwist.Representation O'}
    {F'' : ((H.extendField D').extendField L).Flag} {d'' : F''.Data}
    {ρ'' : (splitTorus D' F''.rank).Hom (H.extendField D').frobeniusTwist}
    {c'' : F''.P → ℕ} {s'' : Split d'' W'' m c''}
    (hs'' : UpperField.Matches F'' ρ'') {a'' : Decomposition V P Q}
    (g'' : Grouped (baseIso (G := H) D' redH.smooth) s'' a'')

theorem compare_trans :
    (compare redH hs' hs'' g' g'').trans (compare redH hs hs' g g') =
      compare redH hs hs'' g g'' :=
  ((identification redH hs hs' g g').trans (identification redH hs' hs'' g' g'')).unique
    (identification redH hs hs'' g g'')
end
end PhaseTwo.LayerChart
