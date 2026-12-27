import PhaseTwo.OrbitFieldMarkedPairForms
import PhaseTwo.OrbitFieldOrder
import PhaseTwo.NormalizeOrbit

/-! Orbit-closure labels form a finite poset, including for nonsplit groups. -/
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
open CharTwo.Extension.OrbitGeometry CharTwo.AstraSprint
open OrbitFieldStabilizer
variable {K A L : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] {G : AffineGroup K A}
    [Field L] [Algebra K L] [CharP L 2] [IsAlgClosed L]
    (red : G.Reductive)

theorem finite_group : Finite (involutionClosures red) := by
  let D := AlgebraicClosure K
  obtain ⟨F⟩ := flag_existence D _ (red.extendField D)
  obtain ⟨d⟩ := F.data_exists (red.extendField D)
  let S := Set.range fun p : (G.extendField D).Involutions →ₐ[D] D =>
    Normalize.orbitKernel ((G.extendField D).involutionAction (red.extendField D).smooth) p
  let : Finite S := Normalize.ideals_finite (red.extendField D) d
  have hm (J : involutionClosures red) : J.val.map (G.scalarI D) ∈ S := by
    obtain ⟨v,hv⟩ := J.property
    exact ⟨_,(Normalize.ideal_is_kernel (red.extendField D) v).symm.trans hv.symm⟩
  let := (Geometric.reductions (R := D) red).2
  exact Finite.of_injective (fun J => (⟨_,hm J⟩ : S))
    (fun _ _ h => Subtype.ext (ideal_injective (G.scalarI_extends D) (congrArg Subtype.val h)))

theorem finite_cone : Finite (coneClosures red) := by
  let := finite_group red
  exact Finite.of_injective (order red).symm (order red).symm.injective

end
end PhaseTwo.OrbitFieldMarkedPair
