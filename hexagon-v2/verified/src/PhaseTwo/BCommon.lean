import PhaseTwo.BLevi
import PhaseTwo.SplitFieldCommon

/-!
# Weights and exact Levi characters in common coordinates

A split maximal torus of the Levi suffices. In particular a common field
and compatible coordinates exist over a finite Galois extension of any
field of characteristic two.
-/
namespace PhaseTwo
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.Lattice
open GroundFiltration HeightField FrobeniusAction UpperField
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 850000
open CharTwo.AstraSprint.Levi (IsLevi)
open HeightKernel GroundSequence GroundCharacter
variable {K A B L : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
    [CommRing B] [Algebra K B] [Algebra.FiniteType K A] [Algebra.FiniteType K B]
    {H : AffineGroup K A} {G : AffineGroup K B} [Field L] [Algebra K L]
    [CharP L 2] [IsAlgClosed L] {ι : H.Hom G}
    (redH : H.Reductive) (red : G.Reductive)
    (hι : IsLevi (ι.scalarExtension (AlgebraicClosure K)))
variable {r : ℕ} {τ : (splitTorus K r).Hom H} (h : SplitMaximal L τ)

def CommonWeights (redH : H.Reductive) (red : G.Reductive)
    (hι : IsLevi (ι.scalarExtension (AlgebraicClosure K))) (h : SplitMaximal L τ) : Prop :=
  ∃ (d : (h.flag redH).Data) (u : ((SplitField.composite redH red hι h).flag red).Data),
    LeviWeights redH red hι d (twistChart τ) ∧
    SplitWeights red u (ι.frobeniusTwist.comp (twistChart τ)) ∧
    sectionSeries red u (ι.frobeniusTwist.comp (twistChart τ)) =
      Formal.sum (extKernelChar red (twistChart τ) ι) id Formal.locallyFinite_id +
        sectionSeries redH d (twistChart τ)

theorem theoremB_common : CommonWeights redH red hι h := by
  obtain ⟨d⟩ := (h.flag redH).data_exists (redH.extendField L)
  obtain ⟨u⟩ := ((SplitField.composite redH red hι h).flag red).data_exists (red.extendField L)
  have h₁ := theoremB_levi_split redH red hι d (h.matches redH)
  have h₂ := theoremB_split red u (SplitField.chart_composite redH red hι h)
  exact ⟨d,u,h₁,h₂,h₂.characters.ext.symm.trans h₁.extSeries⟩

variable [Algebra.IsAlgebraic K L]

theorem theoremB_levi_separably_closed [IsSepClosed K] :
    ∃ (r : ℕ) (τ : (splitTorus K r).Hom H) (hs : SplitMaximal L τ),
      CommonWeights redH red hι hs := by
  obtain ⟨n,t,ht⟩ := (SplitField.separably_closed (L := L) redH).split
  exact ⟨n,t,ht,theoremB_common redH red hι ht⟩

theorem theoremB_levi_galois :
    ∃ E : IntermediateField K L, FiniteDimensional K E ∧ IsGalois K E ∧
      letI := CharP.of_ringHom_of_ne_zero (algebraMap K E) 2 (by decide)
      ∃ (n : ℕ) (t : (splitTorus E n).Hom (H.extendField E)) (ht : SplitMaximal L t),
        CommonWeights (redH.extendField E) (red.extendField E)
          (levi_tower redH red hι E) ht := by
  obtain ⟨E,hf,hg,n,t,ht⟩ := SplitField.split_galois (L := L) redH
  let := CharP.of_ringHom_of_ne_zero (algebraMap K E) 2 (by decide)
  exact ⟨E,hf,hg,n,t,ht,theoremB_common (redH.extendField E) (red.extendField E)
    (levi_tower redH red hι E) ht⟩

end
end PhaseTwo
