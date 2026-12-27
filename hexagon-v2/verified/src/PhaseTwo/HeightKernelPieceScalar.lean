import PhaseTwo.HeightKernelQuotient

/-! # Exact scalar extension of arbitrary pairs of nested subspaces -/

namespace PhaseTwo.HeightKernel
noncomputable section
open CharTwo CharTwo.AffineGroup
open _root_.PhaseTwo.HeightField
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 540000
variable {K M N D : Type} [Field K] [AddCommGroup M] [Module K M]
    [AddCommGroup N] [Module K N] [AddCommGroup D] [Module K D]
    {P Q : Submodule K M} {P' Q' : Submodule K N}


variable {E C R : Type} [Field E] [Algebra K E] [CommRing C] [Algebra K C]
    [CommRing R] [Algebra E R] {j : C →+* R} (h : Scalar.Extends K E j)
    {S T : Submodule K C} {U V : Submodule E R}
    (hs : extendSpace h S = U) (ht : extendSpace h T = V)

theorem piece_inclusion (i : S ≤ T) (k : U ≤ V) (x : E ⊗[K] S) :
    restrictSpace h T V ht ((Submodule.inclusion i).baseChange E x) =
      Submodule.inclusion k (restrictSpace h S U hs x) := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add,map_add,map_add,map_add,hx,hy]
  | tmul c x =>
    apply Subtype.ext
    rw [LinearMap.baseChange_tmul,restrictSpace_tmul,Submodule.coe_inclusion,
      Submodule.coe_inclusion,restrictSpace_tmul]

include hs in
theorem piece_scalar (i : S ≤ T) :
    ∃ e : E ⊗[K] (Piece S T) ≃ₗ[E] Piece U V, ∀ c : E, ∀ x : T,
      e (c ⊗ₜ[K] (project S T x)) = project U V (restrictSpace h T V ht (c ⊗ₜ[K] x)) := by
  have k : U ≤ V := by
    rw [← hs,← ht]
    exact (extend_le h _ _).mpr fun x hx => (mem_ground_extend h T x).mpr (i hx)
  let f := (project S T).baseChange E
  let g := (project U V).comp (restrictSpace h T V ht).toLinearMap
  have hf : Function.Surjective f := LinearMap.baseChange_surjective E (project_onto S T)
  have hg : Function.Surjective g := (project_onto U V).comp (restrictSpace h T V ht).surjective
  have hk : LinearMap.ker f = LinearMap.ker g := by
    have ex := Representation.exact_test E (project_exact i) (project_onto S T)
    rw [show LinearMap.ker f = _ from LinearMap.exact_iff.mp ex]
    apply Submodule.ext
    intro x
    change _ ↔ project U V (restrictSpace h T V ht x) = 0
    rw [project_exact k _]
    constructor
    · rintro ⟨y,rfl⟩
      exact ⟨_,(piece_inclusion h hs ht i k y).symm⟩
    rintro ⟨y,hy⟩
    obtain ⟨z,rfl⟩ := (restrictSpace h S U hs).surjective y
    exact ⟨z,(restrictSpace h T V ht).injective ((piece_inclusion h hs ht i k z).trans hy)⟩
  obtain ⟨e,he⟩ := quotient_equiv hf hg hk
  refine ⟨e,fun c x => ?_⟩
  simpa only [f,g,LinearMap.baseChange_tmul,LinearMap.comp_apply,LinearEquiv.coe_coe]
    using he (c ⊗ₜ[K] x)


end
end PhaseTwo.HeightKernel
