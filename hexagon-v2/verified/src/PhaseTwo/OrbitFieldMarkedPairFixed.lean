import PhaseTwo.OrbitFieldMarkedPairLine
import PhaseTwo.OrbitFieldMarkedPairForms
import PhaseTwo.SplitFieldFixed

/-! A single finite Galois extension, a fixed split torus and every geometric orbit. -/
namespace PhaseTwo.OrbitFieldMarkedPair
noncomputable section
open CharTwo CharTwo.Lattice CharTwo.AffineGroup CharTwo.AffineGroup.Flag
open CharTwo.AffineGroup.Flag.Data CharTwo.AstraSprint.Levi CharTwo.AstraSprint.Lines
open CharTwo.Extension.Rigidity CharTwo.Extension.RootWeights CharTwo.Extension.FixedVector
open CharTwo.Extension.FixedVectorOrbit CharTwo.Extension.Integration
open HeightConjugate KernelField LineField OrbitField
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 960000
open UpperField
variable {K A L : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] {G : AffineGroup K A} [Field L] [Algebra K L]
    [CharP L 2] [IsAlgClosed L] (red : G.Reductive) {x : Null (G.extendField L)}

theorem split_reps {n : ℕ} {σ : (splitTorus K n).Hom G} (h : SplitMaximal L σ)
    (x : Null (G.extendField L)) : HasPair red x :=
  marked_reps red (L := L) ⟨h.flag red,σ,h.chart red⟩ x

theorem geometric_reps (red : G.Reductive) :
    ∃ E : IntermediateField K (AlgebraicClosure K), FiniteDimensional K E ∧ IsGalois K E ∧
      ∃ (n : ℕ) (σ : (splitTorus E n).Hom (G.extendField E)),
        ∀ (D : Type) [Field D] [Algebra E D] [CharP D 2] [IsAlgClosed D],
          SplitMaximal D σ ∧ ∀ y : Null ((G.extendField E).extendField D),
            HasPair (red.extendField E) y := by
  obtain ⟨E,hf,hg,n,σ,hs⟩ := fixed_chart red
  exact ⟨E,hf,hg,n,σ,fun D _ _ _ _ => ⟨hs D,split_reps (red.extendField E) (hs D)⟩⟩

end
end PhaseTwo.OrbitFieldMarkedPair
