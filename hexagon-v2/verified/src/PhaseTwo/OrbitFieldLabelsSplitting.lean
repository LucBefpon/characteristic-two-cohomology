import PhaseTwo.OrbitFieldLabelsOnto

/-! One finite Galois field accounts for all labels over an arbitrary closed overfield. -/
namespace PhaseTwo.OrbitFieldLabels
noncomputable section
open CharTwo CharTwo.Lattice CharTwo.AffineGroup
open CharTwo.AstraSprint CharTwo.AstraSprint.Lines CharTwo.Extension.Integration
open HeightConjugate KernelField LineField OrbitField OrbitFieldStabilizer OrbitFieldMarkedPair
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 900000
open OrbitFieldSplit
variable {K A : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] {G : AffineGroup K A}
    (red : G.Reductive)
variable (L : Type) [Field L] [Algebra K L] [CharP L 2]
variable [IsAlgClosed L]

theorem splitting :
    ∃ (E : IntermediateField K (AlgebraicClosure K)) (_ : FiniteDimensional K E) (_ : IsGalois K E)
      (_ : Algebra E L) (_ : IsScalarTower K E L),
      Function.Surjective (coneExtend red L E) ∧ Function.Surjective (groupExtend red L E) := by
  obtain ⟨E,hf,hg,h⟩ := SplitField.exists_galois (L := AlgebraicClosure K) red
  let f : E →ₐ[K] L := IsAlgClosed.lift
  let a : Algebra E L := f.toRingHom.toAlgebra
  let t : IsScalarTower K E L := IsScalarTower.of_algebraMap_eq fun b => (f.commutes b).symm
  exact ⟨E,hf,hg,a,t,coneExtend_onto red L E h,groupExtend_onto red L E h⟩

end
end PhaseTwo.OrbitFieldLabels
