import PhaseTwo.ParityPath
import CharTwo.VertexScalarDescent

/-!
# Descent along a split chart of the test threefold

The splitting here is over a field extension. Projecting its
coefficients back to the ground field descends divisibility.
-/
namespace PhaseTwo.Parity
noncomputable section
open scoped TensorProduct
open CharTwo CharTwo.Vertex.ScalarRestriction
set_option autoImplicit false

variable {F L R A : Type} [Field F] [Field L] [Algebra F L]
    [CommRing R] [Algebra F R] [CommRing A] [Algebra F A]

theorem normal_of_chart [IsDomain A] [IsIntegrallyClosed A]
    (f : R →ₐ[F] A) (g : A →ₐ[F] R ⊗[F] L)
    (hg : ∀ x, g (f x) = x ⊗ₜ[F] (1 : L)) : IsDomain R ∧ IsIntegrallyClosed R := by
  have hf : Function.Injective f := by
    intro x y h
    apply include_injective F L R
    exact (hg _).symm.trans ((congrArg g h).trans (hg _))
  refine ⟨Function.Injective.isDomain f hf, normal_of_cancel f hf ?_⟩
  rintro a b hb ⟨x,hx⟩
  obtain ⟨ℓ,hℓ⟩ := Module.Projective.exists_dual_eq_one F (one_ne_zero : (1 : L) ≠ 0)
  change f x = a * f b at hx
  have he : b • g a = x ⊗ₜ[F] (1 : L) := by
    rw [Algebra.smul_def,Algebra.TensorProduct.algebraMap_apply,Algebra.algebraMap_self_apply,
      ← hg,← hg,mul_comm,← map_mul,← hx]
  have hp : b * project R ℓ (g a) = x := by
    change b • project R ℓ (g a) = x
    rw [← map_smul,he]
    exact project_one hℓ _
  refine ⟨project R ℓ (g a),mul_left_cancel₀ ((map_ne_zero_iff f hf).mpr hb) ?_⟩
  change f b * f (project R ℓ (g a)) = _
  rw [← map_mul,hp,hx,mul_comm]

end
end PhaseTwo.Parity
