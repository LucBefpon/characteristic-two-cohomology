import PhaseTwo.GaloisProjectionFixed

/-! # Reflection of rational equivariance of an endomorphism -/

namespace PhaseTwo.GaloisProjection
noncomputable section
open CharTwo CharTwo.AffineGroup GaloisAction
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 580000
variable {K E R : Type} [Field K] [Field E] [Algebra K E] [CommRing R] [Algebra K R]
    (p : E ⊗[K] R →ₗ[E] E ⊗[K] R)
    (h : ∀ σ : E ≃ₐ[K] E, GaloisAction.conjugate σ p = p)
variable [IsGalois K E]


variable {A : Type} [CommRing A] [Algebra K A] {G : AffineGroup K A}
    (X : G.AlgebraAction R)

open HeightField

omit [IsGalois K E] in
theorem reflect_equivariant {q : R →ₗ[K] R}
    (ha : (action E X).rep.Intertwines (action E X).rep (q.baseChange E)) :
    X.rep.Intertwines X.rep q := by
  have hu (v : G.Dual) (x : R) :
      (action E X).rep.action (upperDual E v) ((1:E) ⊗ₜ[K] x) =
        (1:E) ⊗ₜ[K] X.rep.action v x :=
    upper_action (Scalar.Extends.original K E R) (action_scalar E X) v x
  apply (Bar.FiniteGroup.intertwines_all _ _ _).mpr
  intro v x
  apply one_injective (K := K) E
  have he := (Bar.FiniteGroup.intertwines_all _ _ _).mp ha (upperDual E v) ((1:E) ⊗ₜ[K] x)
  rwa [LinearMap.baseChange_tmul,hu,hu,LinearMap.baseChange_tmul] at he

theorem ofFixed_equivariant
    (ha : (action E X).rep.Intertwines (action E X).rep p) :
    X.rep.Intertwines X.rep (ofFixed p h) :=
  reflect_equivariant (E := E) X (by rw [ofFixed_base]; exact ha)

theorem ofFixed_stable
    (ha : (action E X).rep.Intertwines (action E X).rep p) :
    X.rep.CoeffStable (LinearMap.range (ofFixed p h)) ∧
      X.rep.CoeffStable (LinearMap.ker (ofFixed p h)) := by
  have he := (Bar.FiniteGroup.intertwines_all _ _ _).mp (ofFixed_equivariant p h X ha)
  constructor
  · rintro u _ ⟨x,rfl⟩
    exact ⟨_,(he u x).symm⟩
  intro u x hx
  rw [LinearMap.mem_ker,← he,LinearMap.mem_ker.mp hx,map_zero]
end
end PhaseTwo.GaloisProjection
