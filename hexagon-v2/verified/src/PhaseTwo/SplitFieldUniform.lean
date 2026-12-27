import PhaseTwo.SplitFieldAscent

/-! # One finite Galois chart for arbitrary algebraically closed comparison fields -/
namespace PhaseTwo.SplitField
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.Lattice HeightConjugate UpperField
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 780000
variable {K A : Type} [Field K] [CommRing A] [Algebra K A] {G : AffineGroup K A}
variable [CharP K 2] [Algebra.FiniteType K A]

omit [CharP K 2] in
theorem Marked.geometric {D : Type} [Field D] [Algebra K D] [IsAlgClosed D] [CharP D 2]
    [Algebra.IsAlgebraic K D] (red : G.Reductive) (h : Marked G D)
    (L : Type) [Field L] [Algebra K L] [CharP L 2] [IsAlgClosed L] : Marked G L := by
  let f : D →ₐ[K] L := IsAlgClosed.lift
  let : Algebra D L := f.toRingHom.toAlgebra
  let : IsScalarTower K D L := IsScalarTower.of_algebraMap_eq fun c => (f.commutes c).symm
  exact h.ascent red L

theorem uniform (red : G.Reductive) :
    ∃ E : IntermediateField K (AlgebraicClosure K), FiniteDimensional K E ∧ IsGalois K E ∧
      ∀ (L : Type) [Field L] [Algebra E L] [CharP L 2] [IsAlgClosed L],
        Marked (G.extendField E) L := by
  obtain ⟨E,hf,hg,h⟩ := exists_galois (L := AlgebraicClosure K) red
  refine ⟨E,hf,hg,fun L _ _ _ _ => ?_⟩
  exact h.geometric (red.extendField E) L

theorem uniform_witness (red : G.Reductive)
    (L : Type) [Field L] [Algebra K L] [CharP L 2] [IsAlgClosed L] :
    ∃ (E : IntermediateField K (AlgebraicClosure K)) (_ : Algebra E L),
      FiniteDimensional K E ∧ IsGalois K E ∧ IsScalarTower K E L ∧
        Marked (G.extendField E) L := by
  obtain ⟨E,hf,hg,h⟩ := uniform red
  let f : E →ₐ[K] L := IsAlgClosed.lift
  let : Algebra E L := f.toRingHom.toAlgebra
  exact ⟨E,_,hf,hg,IsScalarTower.of_algebraMap_eq fun c => (f.commutes c).symm,h L⟩

end
end PhaseTwo.SplitField
