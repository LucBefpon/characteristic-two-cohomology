import PhaseTwo.BFiltered
import PhaseTwo.LayerSplitGalois
import PhaseTwo.SplitFieldIndependent

/-!
# Common coordinates for all the descended filtrations in Theorem B

The two absolute height filtrations use their respective groups. The
restriction kernel and its ambient module instead use the same Levi.
In all cases keep the ground subspaces and the actual cohomology maps.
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
variable {K A B : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A] [CommRing B]
    [Algebra K B] [Algebra.FiniteType K A] [Algebra.FiniteType K B]
    {G : AffineGroup K A} {H : AffineGroup K B}
    (redH : H.Reductive) (ι : H.Hom G) (red : G.Reductive)
    (hι : IsLevi (ι.scalarExtension (AlgebraicClosure K)))
variable {E L : Type} [Field E] [Algebra K E] [CharP E 2] [FiniteDimensional K E] [IsGalois K E]
    [Field L] [Algebra E L] [CharP L 2] [IsAlgClosed L]

structure GaloisWeights (red : G.Reductive) {F : ((G.extendField E).extendField L).Flag}
    (d : F.Data) (σ : (splitTorus E F.rank).Hom (G.extendField E).frobeniusTwist) : Prop where
  split : SplitWeights (red.extendField E) d σ
  ground : ∀ p : GroundSection.Presentations (red.extendField E) d,
    ∃ w : WeightBlock.Simultaneous red split.chart p, WeightBlock.Filtered w

theorem theoremB_at_chart {F : ((G.extendField E).extendField L).Flag}
    (d : F.Data) {σ : (splitTorus E F.rank).Hom (G.extendField E).frobeniusTwist}
    (hs : Matches F σ) : GaloisWeights red d σ := by
  refine ⟨theoremB_split (red.extendField E) d hs,fun p => ?_⟩
  let w := WeightBlock.simultaneous red p hs
  exact ⟨w,w.filtered⟩

variable {n : ℕ} {t : (splitTorus E n).Hom (H.extendField E)} (ht : SplitMaximal L t)

def SharedWeights (redH : H.Reductive) (ι : H.Hom G) (red : G.Reductive)
    (hι : IsLevi (ι.scalarExtension (AlgebraicClosure K))) (ht : SplitMaximal L t) : Prop :=
  let rH := redH.extendField E
  let rG := red.extendField E
  let h := levi_tower redH red hι E
  let σ := twistChart t
  let τ := (ι.scalarExtension E).frobeniusTwist.comp σ
  ∀ (d : (ht.flag rH).Data) (u : ((SplitField.composite rH rG h ht).flag rG).Data),
    GaloisWeights redH d σ ∧ GaloisWeights red u τ ∧
    Isotypic.LeviFiltrations redH ι red d ∧ LayerSplit.Complete redH ι red hι d ∧
    LeviWeights rH rG h d σ ∧
    sectionSeries rG u τ = Formal.sum (extKernelChar rG σ (ι.scalarExtension E))
      id Formal.locallyFinite_id + sectionSeries rH d σ ∧
    ∀ q : ℕ, extChar rG τ q = extKernelChar rG σ (ι.scalarExtension E) q + extChar rH σ q ∧
      barKernelChar rG σ (ι.scalarExtension E) q = extKernelChar rG σ (ι.scalarExtension E) q ∧
      tateKernelChar rG σ (ι.scalarExtension E) q = extKernelChar rG σ (ι.scalarExtension E) q

theorem theoremB_shared : SharedWeights redH ι red hι ht := by
  intro d u
  let rH := redH.extendField E
  let rG := red.extendField E
  let h := levi_tower redH red hι E
  have hH := ht.matches rH
  have hG := SplitField.chart_composite rH rG h ht
  have h₁ := theoremB_levi_split rH rG h d hH
  have h₂ := theoremB_at_chart red u hG
  exact ⟨theoremB_at_chart redH d hH,h₂,Isotypic.levi_filtrations redH ι red hι d hH,
    LayerSplit.complete redH ι red hι d hH,h₁,h₂.split.characters.ext.symm.trans h₁.extSeries,
    fun q => ⟨GroundCharacter.restriction rH rG h d hH q,
      bar_kernel_eq rG _ _ q,tate_kernel_eq rH rG h _ q⟩⟩

end
end PhaseTwo
