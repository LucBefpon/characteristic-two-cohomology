import PhaseTwo.ABDimensionRings

/-! # Dimensions of scalar extensions of individual homogeneous submodules -/

namespace PhaseTwo.ABDimension
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.Local
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 850000
variable {K E M N : Type} [Field K] [Field E] [Algebra K E]
    [AddCommGroup M] [Module K M] [AddCommGroup N] [Module E N]


theorem injective_subtype (E : Type) [Field E] [Algebra K E] (U : Submodule K M) :
    Function.Injective (U.subtype.baseChange E) := by
  obtain ⟨g,hg⟩ := U.subtype.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr U.injective_subtype)
  have hr : (g.baseChange E).comp (U.subtype.baseChange E) = LinearMap.id := by
    rw [← LinearMap.baseChange_comp, hg, LinearMap.baseChange_id]
  exact Function.LeftInverse.injective (g := g.baseChange E)
    fun x => LinearMap.congr_fun hr x

def restrict_base (e : E ⊗[K] M ≃ₗ[E] N) (U : Submodule K M) (V : Submodule E N)
    (h : (U.baseChange E).map e.toLinearMap = V) : E ⊗[K] U ≃ₗ[E] V :=
  (LinearEquiv.ofInjective (U.subtype.baseChange E) (injective_subtype E U)).trans
    ((Submodule.equivMapOfInjective e.toLinearMap e.injective (U.baseChange E)).trans
      (LinearEquiv.ofEq _ _ h))

theorem restrict_base_tmul (e : E ⊗[K] M ≃ₗ[E] N) (U : Submodule K M) (V : Submodule E N)
    (h : (U.baseChange E).map e.toLinearMap = V) (c : E) (x : U) :
    (restrict_base e U V h (c ⊗ₜ[K] x)).val = e (c ⊗ₜ[K] x.val) := rfl

theorem descend_finite (e : E ⊗[K] M ≃ₗ[E] N) [Module.Finite E N] :
    Module.Finite K M := by
  have h := e.rank_eq.trans (Module.finrank_eq_rank E N).symm
  rw [Module.rank_baseChange, Cardinal.lift_id] at h
  exact Module.finite_of_rank_eq_nat h

theorem finrank_scalar (e : E ⊗[K] M ≃ₗ[E] N) :
    Module.finrank K M = Module.finrank E N :=
  Module.finrank_baseChange.symm.trans e.finrank_eq

end
end PhaseTwo.ABDimension
