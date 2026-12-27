import PhaseTwo.IsotypicAll
import PhaseTwo.BCommon

/-! # A common finite Galois splitting field for all six ground filtrations and both characters -/

namespace PhaseTwo.Isotypic
noncomputable section
open CharTwo CharTwo.AffineGroup
open scoped TensorProduct Classical
set_option autoImplicit false
set_option maxHeartbeats 590000
open CharTwo.AstraSprint.Levi
open HeightKernel HeightField FrobeniusAction GroundFiltration GaloisLayer UpperField
variable {K A B : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A] [CommRing B]
    [Algebra K B] [Algebra.FiniteType K A] [Algebra.FiniteType K B]
    {G : AffineGroup K A} {H : AffineGroup K B}
    (redH : H.Reductive) (ι : H.Hom G) (red : G.Reductive)
    (hι : IsLevi (ι.scalarExtension (AlgebraicClosure K)))
    {L : Type} [Field L] [CharP L 2] [IsAlgClosed L]
open GroundCharacter
section Common
variable {E : Type} [Field E] [CharP E 2] [Algebra K E] [Algebra E L]
    {n : ℕ} {t : (splitTorus E n).Hom (H.extendField E)} (ht : SplitMaximal L t)

/-- The chart and root data used to split the six filtrations are also the ones
used in the exact character identity over the splitting field. -/
def Simultaneous (redH : H.Reductive) (ι : H.Hom G) (red : G.Reductive)
    (hι : IsLevi (ι.scalarExtension (AlgebraicClosure K))) (ht : SplitMaximal L t) : Prop :=
  let rH := redH.extendField E
  let rG := red.extendField E
  let h := levi_tower redH red hι E
  let σ := twistChart t
  let τ := (ι.scalarExtension E).frobeniusTwist.comp σ
  ∃ (d : (ht.flag rH).Data) (u : ((SplitField.composite rH rG h ht).flag rG).Data),
    LeviFiltrations redH ι red d ∧
    LeviWeights rH rG h d σ ∧
    SplitWeights rG u τ ∧
    sectionSeries rG u τ = Formal.sum (extKernelChar rG σ (ι.scalarExtension E))
      id Formal.locallyFinite_id + sectionSeries rH d σ

theorem simultaneous [FiniteDimensional K E] [IsGalois K E] :
    Simultaneous redH ι red hι ht := by
  obtain ⟨d,u,h₁,h₂,h₃⟩ := theoremB_common (redH.extendField E) (red.extendField E)
    (levi_tower redH red hι E) ht
  exact ⟨d,u,levi_filtrations redH ι red hι d (ht.matches (redH.extendField E)),h₁,h₂,h₃⟩

end Common

variable [Algebra K L] [Algebra.IsAlgebraic K L]

include hι in
theorem levi_galois :
    ∃ E : IntermediateField K L, FiniteDimensional K E ∧ IsGalois K E ∧
      letI := CharP.of_ringHom_of_ne_zero (algebraMap K E) 2 (by decide)
      ∃ (n : ℕ) (t : (splitTorus E n).Hom (H.extendField E)) (ht : SplitMaximal L t),
        Simultaneous redH ι red hι ht := by
  obtain ⟨E,hf,hg,n,t,ht⟩ := SplitField.split_galois (L := L) redH
  let := CharP.of_ringHom_of_ne_zero (algebraMap K E) 2 (by decide)
  exact ⟨E,hf,hg,n,t,ht,simultaneous redH ι red hι ht⟩
end
end PhaseTwo.Isotypic
