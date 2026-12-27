import PhaseTwo.LineFieldGeometric
import PhaseTwo.PointFieldMinimal

/-! # Descent of a polynomial square root from every parameter over the original field -/
namespace PhaseTwo.LineField
noncomputable section
open CharTwo CharTwo.AffineGroup
open CharTwo.AstraSprint CharTwo.AstraSprint.Lines CharTwo.Extension.Integration
open Polynomial
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 850000

variable {K M : Type} [Field K] [Field M] [Algebra K M]

theorem coefficients_mem [Infinite K] (p : M[X]) (V : Submodule K M)
    (h : ∀ t : K, p.eval (algebraMap K M t) ∈ V) (n : ℕ) : p.coeff n ∈ V := by
  by_contra hn
  obtain ⟨u,hu,hv⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hn inferInstance
  obtain ⟨q,hq,he⟩ := project_polynomial u p n
  have hq0 : q = 0 := by
    apply Polynomial.funext
    intro t
    rw [he,eval_zero]
    apply (Submodule.mem_bot K).mp
    rw [← hv]
    exact ⟨_,h t,rfl⟩
  exact hu (by rw [← hq,hq0,coeff_zero])

variable [CharP K 2]

theorem square_from_values [Infinite K] (E : IntermediateField K M)
    {p : K[X]} {q : M[X]} (hq : q^2 = p.map (algebraMap K M)) :
    (∃ u : E[X], u^2 = p.map (algebraMap K E)) ↔
      ∀ t : K, ∃ z : E, z^2 = algebraMap K E (p.eval t) := by
  constructor
  · rintro ⟨u,hu⟩ t
    exact ⟨u.eval (algebraMap K E t),by rw [← eval_pow,hu,eval_map,eval₂_at_apply]⟩
  intro h
  have he (t : K) : q.eval (algebraMap K M t) ∈ E := by
    obtain ⟨z,hz⟩ := h t
    have e : q.eval (algebraMap K M t) = (z : M) := by
      apply SquarePair.sq_injective K
      rw [← eval_pow,hq,eval_map,eval₂_at_apply]
      exact (congrArg Subtype.val hz).symm
    rw [e]
    exact z.property
  have hm : q ∈ (mapRingHom (algebraMap E M)).range := by
    apply (mem_map_range _).mpr
    intro n
    exact ⟨⟨q.coeff n,coefficients_mem q E.toSubalgebra.toSubmodule he n⟩,rfl⟩
  obtain ⟨u,hu⟩ := hm
  change u.map (algebraMap E M) = q at hu
  refine ⟨u,Polynomial.map_injective _ (algebraMap E M).injective ?_⟩
  rw [Polynomial.map_pow,hu,hq,Polynomial.map_map,← IsScalarTower.algebraMap_eq]

end
end PhaseTwo.LineField
