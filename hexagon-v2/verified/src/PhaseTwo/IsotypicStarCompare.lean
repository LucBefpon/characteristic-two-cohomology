import PhaseTwo.IsotypicStarNatural
import PhaseTwo.CartanStarCoherence

/-! # Independence of the cell subspaces and their supports across splitting fields -/
namespace PhaseTwo.IsotypicStar
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag.Data CharTwo.Lattice
open scoped TensorProduct Classical
set_option autoImplicit false
set_option maxHeartbeats 700000

open Isotypic FrobeniusAction GroundFiltration HeightKernel GaloisLayer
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
    (hs' : UpperField.Matches F' ρ')

variable {a' : Decomposition V P Q}
    (g : Grouped (baseIso (G := H) E redH.smooth) s a)
    (g' : Grouped (baseIso (G := H) D redH.smooth) s' a')


omit [CharP E 2] [CharP D 2] [CharP L 2] [IsAlgClosed L] [Algebra.FiniteType K A] in
theorem layer_same (a a' : Decomposition V P Q)
    (y : (H.extendField L).Point L) (x : L ⊗[K] Piece P Q) :
    test a.pair.layer L y x = test a'.pair.layer L y x := by
  have h : a'.pair.layer.Intertwines a.pair.layer LinearMap.id := by
    apply (Bar.FiniteGroup.intertwines_all _ _ _).mpr
    intro v z
    obtain ⟨z,rfl⟩ := project_onto P Q z
    rw [LinearMap.id_apply,LinearMap.id_apply,a.pair.act_project,a'.pair.act_project]
    apply congrArg (project P Q)
    apply Subtype.ext
    rw [a.pair.act_level,a'.pair.act_level]
  have he := (Representation.intertwines_test _ _ _).mp h L
    (H.relativeFrobenius.point (H.restrictPoint L L y)) x
  rw [LinearMap.baseChange_id,LinearMap.id_apply,LinearMap.id_apply] at he
  exact he

include hs hs' in
theorem compare_cell {i : s.support} {j : s'.support}
    (h : CartanStar.compareWeights redH F F' j.val = i.val) :
    rise L (g.cell i) = rise L (g'.cell j) := by
  apply le_antisymm
  · exact fun _ hx => cell_map redH hs hs' g g' LinearMap.id (layer_same a a') h hx
  have he : CartanStar.compareWeights redH F' F i.val = j.val := by
    rw [← h,CartanStar.compareWeights_trans,CartanStar.compareWeights_self]
    rfl
  exact fun _ hx => cell_map redH hs' hs g' g LinearMap.id (layer_same a' a) he hx

include hs hs' g g' in
theorem compare_support (b : F'.P) :
    CartanStar.compareWeights redH F F' b ∈ s.support ↔ b ∈ s'.support := by
  constructor
  · intro hb
    obtain ⟨j,hj⟩ := cell_target redH hs hs' g g' LinearMap.id (layer_same a a')
      Function.injective_id ⟨_,hb⟩
    exact (CartanStar.compareWeights redH F F').injective hj ▸ j.property
  intro hb
  obtain ⟨i,hi⟩ := cell_target redH hs' hs g' g LinearMap.id (layer_same a' a)
    Function.injective_id ⟨_,hb⟩
  have he : CartanStar.compareWeights redH F F' b = i.val := by
    rw [← show CartanStar.compareWeights redH F' F i.val = b from hi,
      CartanStar.compareWeights_trans,CartanStar.compareWeights_self]
    rfl
  exact he.symm ▸ i.property

end
end PhaseTwo.IsotypicStar
