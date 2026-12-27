import PhaseTwo.IsotypicStar
import PhaseTwo.IsotypicRank
import PhaseTwo.CartanProjectSize

/-! # The change of splitting field preserves the complete multiplicity function -/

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

open Module GroundSection

omit [CharP E 2] [CharP L 2] [IsAlgClosed L] in
theorem image_rank {T : Type} [AddCommGroup T] [Module L T] (P : Submodule E N)
    (e : L ⊗[E] N ≃ₗ[L] T) :
    finrank L ((P.baseChange L).map e.toLinearMap) = finrank E P := by
  let b := (GaloisProjection.changeEquiv P (P.baseChange L) rfl).trans
    (Submodule.equivMapOfInjective e.toLinearMap e.injective (P.baseChange L))
  exact b.finrank_eq.symm.trans Module.finrank_baseChange

omit [CharP K 2] [CharP E 2] [CharP L 2] [IsAlgClosed L] in
theorem rise_rank (P : Submodule E (E ⊗[K] M)) :
    finrank L (rise L P) = finrank E P :=
  image_rank P (cancelBaseChange K E L L M)

include hs hs'

omit [CharP K 2] in
theorem induced_size (μ : F'.P) :
    finrank E (GroundSection.induced d (CartanStar.compareWeights redH F F' μ)) =
      finrank D (GroundSection.induced d' μ) := by
  rw [WeightBlock.section_size (redH.extendField E) hs,WeightBlock.section_size (redH.extendField D) hs']
  let r := (redH.extendField E).extendField L
  let t := (redH.extendField D).extendField L
  let w := (CartanStar.bridge H E D L).matching t F F'
  exact (w.sections d d' r t μ).finrank_eq.symm

theorem multiplicity_at (j : ↥s'.support) :
    c (compareSupport redH hs hs' g g' j).val = c' j.val := by
  have e := congrArg (fun P : Submodule L (L ⊗[K] Piece P Q) => finrank L P)
    (compareSupport_cell redH hs hs' g g' j)
  rw [rise_rank,rise_rank,g.cell_rank,g'.cell_rank,compareSupport_val,induced_size redH hs hs'] at e
  have := s'.finite j.val j.property
  have := InducedHom.nontrivial (redH.extendField D) hs' d' (s'.dominant j.val j.property)
  exact Nat.eq_of_mul_eq_mul_right (Module.finrank_pos) e

include g g' in
theorem multiplicity (μ : F'.P) :
    c (CartanStar.compareWeights redH F F' μ) = c' μ := by
  by_cases h : μ ∈ s'.support
  · exact multiplicity_at redH hs hs' g g' ⟨μ,h⟩
  have h' := not_congr (compare_support redH hs hs' g g' μ) |>.mpr h
  exact (Nat.eq_zero_of_not_pos (mt (s.positive _).mpr h')).trans
    (Nat.eq_zero_of_not_pos (mt (s'.positive _).mpr h)).symm
end
end PhaseTwo.LayerChart
