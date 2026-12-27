import PhaseTwo.NormalOrbitCellMap
import PhaseTwo.CartanStarCoherence

/-! # Independence of the cell subspaces and their supports across splitting fields -/
namespace PhaseTwo.NormalOrbit
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag.Data CharTwo.Lattice
open scoped TensorProduct Classical
set_option autoImplicit false
set_option maxHeartbeats 700000

open Isotypic HeightKernel GaloisLayer
open IsotypicStar (rise)
variable {K E L A M N : Type} [Field K] [Field E] [Algebra K E]
    [Field L] [CharP L 2] [Algebra E L] [Algebra K L] [IsScalarTower K E L] [IsAlgClosed L]
    [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
    [AddCommGroup M] [Module K M] [AddCommGroup N] [Module E N]
    {H : AffineGroup K A} {V : H.Representation M}
    {W : (H.extendField E).Representation N}
    {F : ((H.extendField E).extendField L).Flag} {d : F.Data}
    {ρ : (splitTorus E F.rank).Hom (H.extendField E)}
    {m : ℤ} {s : Split d W m} {P Q : Submodule K M}
    {a : Decomposition V P Q} (redH : H.Reductive) (hs : ∀ t, (ρ.scalarExtension L).point (UpperField.parameter E t) = F.T.τ t)

variable {D O : Type} [Field D] [Algebra K D] [Algebra D L]
    [IsScalarTower K D L] [AddCommGroup O] [Module D O]
    {W' : (H.extendField D).Representation O}
    {F' : ((H.extendField D).extendField L).Flag} {d' : F'.Data}
    {ρ' : (splitTorus D F'.rank).Hom (H.extendField D)}
    {s' : Split d' W' m}
    (hs' : ∀ t, (ρ'.scalarExtension L).point (UpperField.parameter D t) = F'.T.τ t)

variable {a' : Decomposition V P Q}
    (g : Grouped (identity (H.extendField E)) s a)
    (g' : Grouped (identity (H.extendField D)) s' a')


omit [CharP L 2] [IsAlgClosed L] [Algebra.FiniteType K A] in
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
    (H.restrictPoint L L y) x
  rw [LinearMap.baseChange_id,LinearMap.id_apply,LinearMap.id_apply] at he
  exact he

include hs hs' in
theorem compare_cell {i : s.support} {j : s'.support}
    (h : CartanStar.compareLabels redH d d' j.val = i.val) :
    rise L (g.cell i) = rise L (g'.cell j) := by
  apply le_antisymm
  · exact fun _ hx => cell_map redH hs hs' g g' LinearMap.id (layer_same a a')
      (congrArg Subtype.val h) hx
  have he : CartanStar.compareLabels redH d' d i.val = j.val := by
    rw [← h,CartanStar.compareLabels_trans,CartanStar.compareLabels_self]
  exact fun _ hx => cell_map redH hs' hs g' g LinearMap.id (layer_same a' a)
    (congrArg Subtype.val he) hx

include hs hs' g g' in
theorem compare_support (b : d'.Λ) :
    CartanStar.compareLabels redH d d' b ∈ s.support ↔ b ∈ s'.support := by
  constructor
  · intro hb
    obtain ⟨j,hj⟩ := cell_target redH hs hs' g g' LinearMap.id (layer_same a a')
      Function.injective_id ⟨_,hb⟩
    have he : CartanStar.compareLabels redH d d' j.val =
        CartanStar.compareLabels redH d d' b := Subtype.ext hj
    exact (CartanStar.compareLabels redH d d').injective he ▸ j.property
  intro hb
  obtain ⟨i,hi⟩ := cell_target redH hs' hs g' g LinearMap.id (layer_same a' a)
    Function.injective_id ⟨_,hb⟩
  have he : CartanStar.compareLabels redH d d' b = i.val := by
    rw [← show CartanStar.compareLabels redH d' d i.val = b from Subtype.ext hi,
      CartanStar.compareLabels_trans,CartanStar.compareLabels_self]
  exact he.symm ▸ i.property

end
end PhaseTwo.NormalOrbit
