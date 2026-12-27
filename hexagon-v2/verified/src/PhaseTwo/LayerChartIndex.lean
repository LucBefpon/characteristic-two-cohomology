import PhaseTwo.IsotypicStar

/-! # Canonical bijection of the ground summand indices, independent of representative -/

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

def index (v : a'.I) : a.I :=
  g.index (compareSupport redH hs hs' g g' (g'.onto v).choose)

theorem index_apply (j : ↥s'.support) :
    index redH hs hs' g g' (g'.index j) = g.index (compareSupport redH hs hs' g g' j) :=
  (compareIndex_iff redH hs hs' g g' _ _).mpr (g'.onto _).choose_spec

theorem inverse_index (v : a'.I) :
    index redH hs' hs g' g (index redH hs hs' g g' v) = v := by
  obtain ⟨j,rfl⟩ := g'.onto v
  rw [index_apply,index_apply,← compareSupport_symm redH hs hs' g g',Equiv.symm_apply_apply]

def compare : a'.I ≃ a.I where
  toFun := index redH hs hs' g g'
  invFun := index redH hs' hs g' g
  left_inv := inverse_index redH hs hs' g g'
  right_inv := inverse_index redH hs' hs g' g

theorem compare_apply (j : ↥s'.support) :
    compare redH hs hs' g g' (g'.index j) = g.index (compareSupport redH hs hs' g g' j) :=
  index_apply redH hs hs' g g' j

theorem compare_symm : (compare redH hs hs' g g').symm = compare redH hs' hs g' g := rfl
end
end PhaseTwo.LayerChart
