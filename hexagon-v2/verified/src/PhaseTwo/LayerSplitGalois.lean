import PhaseTwo.LayerSplitAll
import PhaseTwo.IsotypicGalois

/-! # The split layer theorem and the exact character identity in one finite Galois chart -/

namespace PhaseTwo.LayerSplit
noncomputable section
open CharTwo CharTwo.AffineGroup HeightKernel HeightField GroundSequence Isotypic
open scoped TensorProduct Classical
set_option autoImplicit false
set_option maxHeartbeats 620000
open FrobeniusAction CharTwo.AstraSprint.Levi
variable {K A B : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A] [CommRing B]
    [Algebra K B] [Algebra.FiniteType K A] [Algebra.FiniteType K B]
    {G : AffineGroup K A} {H : AffineGroup K B}
    (redH : H.Reductive) (ι : H.Hom G) (red : G.Reductive)
    (hι : IsLevi (ι.scalarExtension (AlgebraicClosure K)))
open UpperField
variable {L : Type} [Field L] [Algebra K L] [CharP L 2] [IsAlgClosed L]
    [Algebra.IsAlgebraic K L]

open GroundCharacter

theorem galois :
    ∃ E : IntermediateField K L, FiniteDimensional K E ∧ IsGalois K E ∧
      letI := CharP.of_ringHom_of_ne_zero (algebraMap K E) 2 (by decide)
      ∃ (n : ℕ) (t : (splitTorus E n).Hom (H.extendField E)) (ht : SplitMaximal L t),
        let rH := redH.extendField E
        let rG := red.extendField E
        let h := levi_tower redH red hι E
        let σ := twistChart t
        let τ := (ι.scalarExtension E).frobeniusTwist.comp σ
        ∃ (d : (ht.flag rH).Data) (u : ((SplitField.composite rH rG h ht).flag rG).Data),
          Complete redH ι red hι d ∧ LeviFiltrations redH ι red d ∧
          LeviWeights rH rG h d σ ∧ SplitWeights rG u τ ∧
          sectionSeries rG u τ = Formal.sum (extKernelChar rG σ (ι.scalarExtension E))
            id Formal.locallyFinite_id + sectionSeries rH d σ := by
  obtain ⟨E,hf,hg,n,t,ht,d,u,h₀,h₁,h₂,h₃⟩ := levi_galois (L := L) redH ι red hι
  let := CharP.of_ringHom_of_ne_zero (algebraMap K E) 2 (by decide)
  exact ⟨E,hf,hg,n,t,ht,d,u,complete redH ι red hι d (ht.matches (redH.extendField E)),
    h₀,h₁,h₂,h₃⟩
end
end PhaseTwo.LayerSplit
