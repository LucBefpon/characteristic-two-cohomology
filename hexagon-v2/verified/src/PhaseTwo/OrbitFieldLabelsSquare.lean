import PhaseTwo.OrbitFieldLabelsExtension

/-! Compatibility of the two order embeddings with the orbit correspondence in a tower. -/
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
variable (F : Type) [Field F] [Algebra K F] [CharP F 2] [Algebra F E] [IsScalarTower K F E]
open SquarePair

theorem transition_backward (x : (G.extendField F).Cone) :
    groupTransition red E F (backward (red.extendField F) x) =
    backward (red.extendField E) (coneTransition red E F x) := by
  obtain ⟨s,hs⟩ := (coneModel red F).expand x
  rw [← hs]
  simp only [map_sum,Algebra.smul_def,map_mul,backward_scalar,← backward_field red F, map_pow,
    (coneTransition_extends red E F).scalar,(groupTransition_extends red E F).scalar]
  simp only [coneTransition,groupTransition,transition_apply,backward_field red E]

theorem transition_forward (x : (G.extendField F).Involutions) :
    coneTransition red E F (forward (red.extendField F) x) =
    forward (red.extendField E) (groupTransition red E F x) := by
  obtain ⟨s,hs⟩ := (groupModel red F).expand x
  rw [← hs]
  simp only [map_sum,Algebra.smul_def,map_mul,forward_scalar,← forward_field red F, map_pow,
    (coneTransition_extends red E F).scalar,(groupTransition_extends red E F).scalar]
  simp only [coneTransition,groupTransition,transition_apply,forward_field red E]

theorem order_extend (J : involutionClosures (red.extendField F)) :
    order (red.extendField E) (groupExtend red E F J) =
      coneExtend red E F (order (red.extendField F) J) := by
  apply le_antisymm
  · apply (order (red.extendField E)).symm.le_iff_le.mp
    rw [OrderIso.symm_apply_apply]
    change J.val.map (groupTransition red E F) ≤
      ((order (red.extendField F) J).val.map (coneTransition red E F)).comap
        (forward (red.extendField E))
    apply Ideal.map_le_iff_le_comap.mpr
    intro x hx
    rw [Ideal.mem_comap,Ideal.mem_comap,← transition_forward]
    apply Ideal.mem_map_of_mem
    change x ∈ (order (red.extendField F) J).val.comap (forward (red.extendField F))
    rw [← order_symm,OrderIso.symm_apply_apply]
    exact hx
  change (order (red.extendField F) J).val.map (coneTransition red E F) ≤
    (J.val.map (groupTransition red E F)).comap (backward (red.extendField E))
  apply Ideal.map_le_iff_le_comap.mpr
  intro x hx
  rw [Ideal.mem_comap,Ideal.mem_comap,← transition_backward]
  apply Ideal.mem_map_of_mem
  exact hx

end
end PhaseTwo.OrbitFieldLabels
