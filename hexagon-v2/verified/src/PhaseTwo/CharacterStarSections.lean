import PhaseTwo.CharacterStarInduced
import PhaseTwo.CharacterStarFull
import PhaseTwo.CartanStarAbsolute

/-! # Galois transport and comparison for individual terms of the character formula -/
namespace PhaseTwo.CharacterStar
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.Lattice
open scoped TensorProduct Classical
open IsotypicStar FrobeniusAction HeightField HeightKernel
set_option autoImplicit false
set_option maxHeartbeats 780000
open GroundCharacter GroundFiltration
open CharTwo.AstraSprint.Levi (IsLevi)
open CartanStar
variable {K A : Type} [Field K] [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
    {H : AffineGroup K A} (redH : H.Reductive)
variable {E L : Type} [Field E] [Algebra K E] [CharP E 2] [Field L] [Algebra K L]
    [Algebra E L] [IsScalarTower K E L]
variable [CharP L 2] [IsAlgClosed L] {F : ((H.extendField E).extendField L).Flag}
    {ρ : (splitTorus E F.rank).Hom (H.extendField E).frobeniusTwist}
    (hs : UpperField.Matches F ρ)
variable (d : F.Data)

omit [CharP E 2] in
theorem costandard_rank (σ : L ≃ₐ[K] L) (a b : F.P) :
    let r := (redH.extendField E).extendField L
    Module.rank L (d.schemeWeight (d.costandard r (based redH F σ a)) (based redH F σ b)) =
      Module.rank L (d.schemeWeight (d.costandard r a) b) := by
  let r := (redH.extendField E).extendField L
  let sep := ((H.extendField E).extendField L).separating_of_smooth r.smooth
  let w := move H E σ
  let d' := w.data sep d
  obtain ⟨g,⟨c⟩⟩ := Isomorphism.inner_alignment r (w.flag F) F
  dsimp only
  rw [based_eq redH F c,(c.costandardWeight d' d r r (c.e.symm a) (c.e.symm b)).rank_eq,
    c.e.apply_symm_apply,c.e.apply_symm_apply]
  exact (move_rank w r d d' a b).symm

include hs

theorem section_weight (σ : L ≃ₐ[K] L) (a b : F.P) :
    let X := (H.extendField E).frobeniusTwist.leftRegular
    Module.finrank E ↥(GroundSection.induced d (based redH F σ a) ⊓
      GroundCharacter.space ρ X (based redH F σ b)) =
    Module.finrank E ↥(GroundSection.induced d a ⊓ GroundCharacter.space ρ X b) := by
  dsimp only
  rw [section_rank hs (redH.extendField E) d,section_rank hs (redH.extendField E) d]
  exact congrArg Cardinal.toNat (costandard_rank redH d σ a b)

theorem section_star (σ : L ≃ₐ[K] L) (i : d.Λ) :
    reindex (based redH F σ) (sectionChar (σ := ρ) (redH.extendField E) d i) =
      sectionChar (σ := ρ) (redH.extendField E) d (basedLabel redH d σ i) := by
  apply reindex_eq
  intro b
  rw [sectionChar,sectionChar,GroundCharacter.coeff,GroundCharacter.coeff]
  exact congrArg Nat.cast (section_weight redH hs d σ i.val b)

variable {D : Type} [Field D] [Algebra K D] [CharP D 2] [Algebra D L] [IsScalarTower K D L]
    {F' : ((H.extendField D).extendField L).Flag}
    {τ : (splitTorus D F'.rank).Hom (H.extendField D).frobeniusTwist}
    (ht : UpperField.Matches F' τ)
variable (d' : F'.Data)
include ht

theorem section_compare (j : d'.Λ) :
    reindex (compareWeights redH F F') (sectionChar (σ := τ) (redH.extendField D) d' j) =
      sectionChar (σ := ρ) (redH.extendField E) d (compareLabels redH d d' j) := by
  let r := (redH.extendField E).extendField L
  let s := (redH.extendField D).extendField L
  rw [section_eq ht,section_eq hs]
  exact ((bridge H E D L).matching s F F').section_character d d' r s j

end
end PhaseTwo.CharacterStar
