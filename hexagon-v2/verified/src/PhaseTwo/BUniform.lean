import PhaseTwo.BShared
import PhaseTwo.SplitFieldFixed

/-!
# One splitting field and one torus for all ambient groups

Fix the reductive group H over K. Its splitting field and torus work
simultaneously for every realization of H as a Levi, in all degrees
of all three theories and with every algebraically closed comparison field.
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
variable {n : ℕ} {t : (splitTorus E n).Hom (H.extendField E)} (ht : SplitMaximal L t)

structure UniformChart (redH : H.Reductive) (ht : SplitMaximal L t) : Prop where
  flags : Nonempty (ht.flag (redH.extendField E)).Data
  weights : ∀ d : (ht.flag (redH.extendField E)).Data, GaloisWeights redH d (twistChart t)
  ambient : ∀ {A : Type} [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
    {G : AffineGroup K A} (ι : H.Hom G) (red : G.Reductive)
    (hι : IsLevi (ι.scalarExtension (AlgebraicClosure K))),
    Nonempty ((SplitField.composite (redH.extendField E) (red.extendField E)
      (levi_tower redH red hι E) ht).flag (red.extendField E)).Data ∧
    SharedWeights redH ι red hι ht

theorem theoremB_uniform_chart : UniformChart redH ht := by
  refine ⟨(ht.flag _).data_exists ((redH.extendField E).extendField L),
    fun d => theoremB_at_chart redH d (ht.matches _), ?_⟩
  intro A _ _ _ G ι r hι
  exact ⟨Flag.data_exists _ ((r.extendField E).extendField L),theoremB_shared redH ι r hι ht⟩

def UniformWeights (redH : H.Reductive) : Prop :=
  ∃ (E : IntermediateField K (AlgebraicClosure K)) (hf : FiniteDimensional K E)
    (hg : IsGalois K E),
    letI := CharP.of_ringHom_of_ne_zero (algebraMap K E) 2 (by decide)
    letI := hf
    letI := hg
    ∃ (n : ℕ) (t : (splitTorus E n).Hom (H.extendField E)),
      ∀ (L : Type) [Field L] [Algebra E L] [CharP L 2] [IsAlgClosed L],
        ∃ ht : SplitMaximal L t, UniformChart redH ht

theorem theoremB_uniform : UniformWeights redH := by
  obtain ⟨E,hf,hg,n,t,h⟩ := fixed_chart redH
  let := CharP.of_ringHom_of_ne_zero (algebraMap K E) 2 (by decide)
  exact ⟨E,hf,hg,n,t,fun L _ _ _ _ => ⟨h L,theoremB_uniform_chart redH (h L)⟩⟩

theorem theoremB_arbitrary_field :
    RationalWeights red ∧ FilteredCoordinates red (AlgebraicClosure K) ∧ UniformWeights red :=
  ⟨theoremB_orbit red,theoremB_filtered red _,theoremB_uniform red⟩

end
end PhaseTwo
