import PhaseTwo.NormalOrbitRowMap

/-! # Functoriality of the geometric cells for maps of the actual subquotients -/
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

variable {M' : Type} [AddCommGroup M'] [Module K M']
    {V' : H.Representation M'} {P' Q' : Submodule K M'}
    {a' : Decomposition V' P' Q'}
    (g : Grouped (identity (H.extendField E)) s a)
    (g' : Grouped (identity (H.extendField D)) s' a')
    (T : (L ⊗[K] Piece P Q) →ₗ[L] L ⊗[K] Piece P' Q')
    (hT : ∀ y x, T (test a.pair.layer L y x) = test a'.pair.layer L y (T x))


def transfer : (L ⊗[E] N) →ₗ[L] L ⊗[D] O :=
  (layerIso g'.change L).toLinearMap.comp (T.comp (layerIso g.change L).symm.toLinearMap)

omit [CharP L 2] [Algebra.FiniteType K A] in
theorem transfer_apply (x : L ⊗[K] Piece P Q) :
    transfer g g' T (layerIso g.change L x) = layerIso g'.change L (T x) := by
  change layerIso g'.change L (T ((layerIso g.change L).symm (layerIso g.change L x))) = _
  rw [LinearEquiv.symm_apply_apply]

include hT in
omit [CharP L 2] [Algebra.FiniteType K A] in
theorem transfer_test_map (y : ((H.extendField E).extendField L).Point L) (x : L ⊗[E] N) :
    transfer g g' T (test W L y x) = test W' L ((CartanStar.bridge H E D L).hom.point y)
      (transfer g g' T x) := by
  obtain ⟨x,rfl⟩ := (layerIso g.change L).surjective x
  rw [test_change,transfer_apply,transfer_apply,test_change,hT]
  have he : (H.towerIso D L).inv.point ((CartanStar.bridge H E D L).hom.point y) =
      (H.towerIso E L).inv.point y :=
    (H.towerIso D L).inv_point ((H.towerIso E L).inv.point y)
  rw [he]

include hs hs' hT in
theorem cell_map {i : s.support} {j : s'.support}
    (he : CartanStar.compareWeights redH F F' j.val.val = i.val.val)
    {x : L ⊗[K] Piece P Q} (hx : x ∈ rise L (g.cell i)) :
    T x ∈ rise L (g'.cell j) := by
  rw [cell_iff,← transfer_apply g g']
  exact row_preserved (redH.extendField E) (redH.extendField D) hs hs'
    (CartanStar.bridge H E D L) _ (transfer_test_map g g' T hT) he ((cell_iff g _ _).mp hx)

include hs hs' g g' hT in
theorem cell_target (hi : Function.Injective T) (i : s.support) :
    ∃ j : s'.support, CartanStar.compareWeights redH F F' j.val.val = i.val.val := by
  refine supported (redH.extendField E) (redH.extendField D) hs hs'
    (CartanStar.bridge H E D L) _ (transfer_test_map g g' T hT) s' ?_ i
  exact (layerIso g'.change L).injective.comp (hi.comp (layerIso g.change L).symm.injective)

include hs hs' in
theorem cell_natural (f : Piece P Q →ₗ[K] Piece P' Q')
    (hf : a.pair.layer.Intertwines a'.pair.layer f)
    {i : s.support} {j : s'.support} (he : CartanStar.compareWeights redH F F' j.val.val = i.val.val)
    {x : L ⊗[K] Piece P Q} (hx : x ∈ rise L (g.cell i)) :
    f.baseChange L x ∈ rise L (g'.cell j) :=
  cell_map redH hs hs' g g' (f.baseChange L)
    (fun _ z => ((Representation.intertwines_test _ _ _).mp hf L _ z).symm) he hx

include hs hs' g' hT in
theorem cell_killed (i : s.support)
    (hn : ∀ j : s'.support, CartanStar.compareWeights redH F F' j.val.val ≠ i.val.val)
    {x : L ⊗[K] Piece P Q} (hx : x ∈ rise L (g.cell i)) : T x = 0 := by
  apply (layerIso g'.change L).injective
  rw [map_zero,← transfer_apply g g']
  apply entry_ext s'
  intro j
  rw [map_zero]
  exact row_zero (redH.extendField E) (redH.extendField D) hs hs'
    (CartanStar.bridge H E D L) _ (transfer_test_map g g' T hT)
    j (hn j) ((cell_iff g _ _).mp hx)

include hs hs' g' in
theorem cell_killed_natural (f : Piece P Q →ₗ[K] Piece P' Q')
    (hf : a.pair.layer.Intertwines a'.pair.layer f) (i : s.support)
    (hn : ∀ j : s'.support, CartanStar.compareWeights redH F F' j.val.val ≠ i.val.val)
    {x : L ⊗[K] Piece P Q} (hx : x ∈ rise L (g.cell i)) : f.baseChange L x = 0 :=
  cell_killed redH hs hs' g g' (f.baseChange L)
    (fun _ z => ((Representation.intertwines_test _ _ _).mp hf L _ z).symm) i hn hx

end
end PhaseTwo.NormalOrbit
