import PhaseTwo.IsotypicStarNatural

/-! # Equivariant maps kill any whole isotypic cell absent from the target -/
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

variable {M' : Type} [AddCommGroup M'] [Module K M']
    {V' : H.frobeniusTwist.Representation M'} {P' Q' : Submodule K M'}
    {a' : Decomposition V' P' Q'}
    (g : Grouped (baseIso (G := H) E redH.smooth) s a)
    (g' : Grouped (baseIso (G := H) D redH.smooth) s' a')
    (T : (L ⊗[K] Piece P Q) →ₗ[L] L ⊗[K] Piece P' Q')
    (hT : ∀ y x, T (test a.pair.layer L y x) = test a'.pair.layer L y (T x))


include hs hs' g' hT in
theorem cell_killed (i : s.support)
    (hn : ∀ j : s'.support, CartanStar.compareWeights redH F F' j.val ≠ i.val)
    {x : L ⊗[K] Piece P Q} (hx : x ∈ rise L (g.cell i)) : T x = 0 := by
  apply (layerIso g'.change L).injective
  rw [map_zero,← transfer_apply redH g g']
  apply entry_ext s'
  intro j k
  rw [map_zero]
  exact row_zero (redH.extendField E) (redH.extendField D) hs hs'
    (CartanStar.bridge H E D L) _ (transfer_test_map redH g g' T hT)
    j (hn j) ((cell_iff g _ _).mp hx) k

include hs hs' g' in
theorem cell_killed_natural (f : Piece P Q →ₗ[K] Piece P' Q')
    (hf : a.pair.layer.Intertwines a'.pair.layer f) (i : s.support)
    (hn : ∀ j : s'.support, CartanStar.compareWeights redH F F' j.val ≠ i.val)
    {x : L ⊗[K] Piece P Q} (hx : x ∈ rise L (g.cell i)) : f.baseChange L x = 0 :=
  cell_killed redH hs hs' g g' (f.baseChange L)
    (fun _ z => ((Representation.intertwines_test _ _ _).mp hf L _ z).symm) i hn hx

end
end PhaseTwo.IsotypicStar
