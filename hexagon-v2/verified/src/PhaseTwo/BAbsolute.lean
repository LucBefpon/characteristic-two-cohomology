import PhaseTwo.BUniform
import PhaseTwo.CharacterStar

/-! # The absolute characters and uniform rational filtrations of Theorem B -/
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
variable {n : ℕ} {t : (splitTorus E n).Hom (H.extendField E)} (ht : SplitMaximal L t)
open CharacterStar

section
variable [Algebra K L] [IsScalarTower K E L]

structure AbsoluteChart (redH : H.Reductive) (ht : SplitMaximal L t) : Prop where
  uniform : UniformChart redH ht
  absolute : ∀ d : (ht.flag (redH.extendField E)).Data,
    CharacterStar.Invariants redH (ht.matches (redH.extendField E)) d
  comparison : ∀ (d : (ht.flag (redH.extendField E)).Data)
    {D : Type} [Field D] [Algebra K D] [CharP D 2] [Algebra D L] [IsScalarTower K D L]
    {F' : ((H.extendField D).extendField L).Flag} (d' : F'.Data)
    {τ : (splitTorus D F'.rank).Hom (H.extendField D).frobeniusTwist},
    Matches F' τ → CharacterStar.Comparison redH d d' (twistChart t) τ

theorem theoremB_absolute_chart : AbsoluteChart redH ht :=
  ⟨theoremB_uniform_chart redH ht,fun d => invariants redH (ht.matches _) d,
    fun d => fun d' => fun h => comparison_full redH (ht.matches _) d h d'⟩

end

def AbsoluteWeights (redH : H.Reductive) : Prop :=
  ∃ (E : IntermediateField K (AlgebraicClosure K)) (hf : FiniteDimensional K E)
    (hg : IsGalois K E),
    letI := CharP.of_ringHom_of_ne_zero (algebraMap K E) 2 (by decide)
    letI := hf
    letI := hg
    ∃ (n : ℕ) (t : (splitTorus E n).Hom (H.extendField E)),
      ∀ (L : Type) [Field L] [Algebra E L] [CharP L 2] [IsAlgClosed L],
        letI := Algebra.compHom L (algebraMap K E)
        letI := IsScalarTower.of_compHom K E L
        ∃ ht : SplitMaximal L t, AbsoluteChart redH ht

theorem theoremB_absolute :
    RationalWeights red ∧ FilteredCoordinates red (AlgebraicClosure K) ∧ AbsoluteWeights red := by
  obtain ⟨E,hf,hg,n,t,h⟩ := fixed_chart red
  let := CharP.of_ringHom_of_ne_zero (algebraMap K E) 2 (by decide)
  refine ⟨theoremB_orbit red,theoremB_filtered red _,E,hf,hg,n,t,?_⟩
  intro L _ _ _ _
  let := Algebra.compHom L (algebraMap K E)
  let := IsScalarTower.of_compHom K E L
  exact ⟨h L,theoremB_absolute_chart red (h L)⟩

end
end PhaseTwo
