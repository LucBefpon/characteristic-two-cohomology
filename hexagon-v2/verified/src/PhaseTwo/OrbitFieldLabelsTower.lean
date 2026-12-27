import PhaseTwo.OrbitFieldLabelsSemilinear

/-! Comparing the actions of field automorphisms on direct and iterated scalar extensions. -/
namespace PhaseTwo.OrbitFieldLabels
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.AlgebraAction
open OrbitField OrbitFieldSplit HeightField
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 860000
variable {K B : Type} [Field K] [CommRing B] [Algebra K B]
variable {L C : Type} [Field L] [Algebra K L] [CommRing C] [Algebra L C]
    {j : B →+* C} (h : Scalar.Extends K L j)
variable {E D U : Type} [Field E] [Algebra K E] [Algebra E L] [IsScalarTower K E L]
    [CommRing D] [Algebra E D] [CommRing U] [Algebra L U]
    {i : B →+* D} {k : D →+* U} (v : Scalar.Extends K E i) (w : Scalar.Extends E L k)

def transition : D →+* C := (models (compose v w) h).toRingHom.comp k

theorem transition_apply (b : B) : transition h v w (i b) = j b :=
  models_apply (compose v w) h b

theorem transition_extends : Scalar.Extends E L (transition h v w) := by
  refine ⟨w.equiv.trans (models (compose v w) h), fun c => ?_⟩
  rw [AlgEquiv.trans_apply,w.equiv_one]
  rfl

theorem transition_smul (c : E) (x : D) :
    transition h v w (c • x) = algebraMap E L c • transition h v w x := by
  rw [Algebra.smul_def,map_mul,(transition_extends h v w).scalar,Algebra.smul_def]

theorem transition_map (I : Ideal B) : (I.map i).map (transition h v w) = I.map j := by
  rw [Ideal.map_map,show (transition h v w).comp i = j from RingHom.ext (transition_apply h v w)]

variable (σ : E ≃ₐ[K] E) (τ : L ≃ₐ[K] L)
    (he : ∀ x, τ (algebraMap E L x) = algebraMap E L (σ x))

include he in
theorem coefficient_transition (x : D) :
    coefficient h τ (transition h v w x) = transition h v w (coefficient v σ x) := by
  obtain ⟨s,hs⟩ := v.expand x
  rw [← hs]
  simp only [map_sum,coefficient_smul,transition_smul,transition_apply,coefficient_ground,he]

include he in
theorem translate_transition (I : Ideal D) :
    translate h τ (I.map (transition h v w)) = (translate v σ I).map (transition h v w) := by
  unfold translate
  rw [Ideal.map_map,Ideal.map_map]
  exact congrArg (fun f => I.map f) (RingHom.ext (coefficient_transition h v w σ τ he))

theorem coefficient_restrict (ρ : L ≃ₐ[E] L) (x : C) :
    coefficient (transition_extends h v w) ρ x = coefficient h (ρ.restrictScalars K) x := by
  obtain ⟨s,hs⟩ := h.expand x
  have ht (b : B) : coefficient (transition_extends h v w) ρ (j b) = j b := by
    rw [← transition_apply h v w,coefficient_ground]
  rw [← hs]
  simp only [map_sum,coefficient_smul,ht,coefficient_ground]
  rfl

theorem translate_restrict (ρ : L ≃ₐ[E] L) (I : Ideal C) :
    translate (transition_extends h v w) ρ I = translate h (ρ.restrictScalars K) I :=
  congrArg (fun f => I.map f) (RingHom.ext (coefficient_restrict h v w ρ))

end
end PhaseTwo.OrbitFieldLabels
