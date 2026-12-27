import PhaseTwo.OrbitFieldLabelsMove

/-! Compatibility with the squaring correspondence between the two closure posets. -/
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
variable (E : Type) [Field E] [Algebra K E] [CharP E 2]
open SquarePair
variable (σ : E ≃ₐ[K] E)

theorem coefficient_backward (x : (G.extendField E).Cone) :
    coefficient (groupModel red E) σ (backward (red.extendField E) x) =
    backward (red.extendField E) (coefficient (coneModel red E) σ x) := by
  obtain ⟨s,hs⟩ := (coneModel red E).expand x
  rw [← hs]
  simp only [map_sum,Algebra.smul_def,map_mul,backward_scalar,← backward_field red E, map_pow,
    coefficient_scalar,coefficient_ground]

theorem coefficient_forward (x : (G.extendField E).Involutions) :
    coefficient (coneModel red E) σ (forward (red.extendField E) x) =
    forward (red.extendField E) (coefficient (groupModel red E) σ x) := by
  obtain ⟨s,hs⟩ := (groupModel red E).expand x
  rw [← hs]
  simp only [map_sum,Algebra.smul_def,map_mul,forward_scalar,← forward_field red E, map_pow,
    coefficient_scalar,coefficient_ground]

theorem order_move (J : involutionClosures (red.extendField E)) :
    order (red.extendField E) ((groupLabels red E).move σ J) =
    (coneLabels red E).move σ (order (red.extendField E) J) := by
  apply Subtype.ext
  rw [order_apply,group_move,cone_move,order_apply]
  ext y
  obtain ⟨x,rfl⟩ := (coefficient (coneModel red E) σ).surjective y
  rw [translate_mem,Ideal.mem_comap,← coefficient_backward red E σ,translate_mem,Ideal.mem_comap]

theorem inverse_move (I : coneClosures (red.extendField E)) :
    (order (red.extendField E)).symm ((coneLabels red E).move σ I) =
    (groupLabels red E).move σ ((order (red.extendField E)).symm I) := by
  apply (order (red.extendField E)).injective
  rw [order_move,OrderIso.apply_symm_apply,OrderIso.apply_symm_apply]

theorem order_stabilizer (J : involutionClosures (red.extendField E)) :
    (coneLabels red E).stabilizer (order (red.extendField E) J) = (groupLabels red E).stabilizer J := by
  ext τ
  rw [LabelAction.mem_stabilizer,LabelAction.mem_stabilizer,← order_move]
  exact (order (red.extendField E)).injective.eq_iff

theorem order_field (J : involutionClosures (red.extendField E)) :
    (coneLabels red E).field (order (red.extendField E) J) = (groupLabels red E).field J :=
  congrArg IntermediateField.fixedField (order_stabilizer red E J)

end
end PhaseTwo.OrbitFieldLabels
