import CharTwo.BarTruncatedGeneration
import CharTwo.BarTruncatedModel

/-!
# Classification of a height-one fiber of extremal length

This proof uses only the augmented commutative algebra. The resulting
isomorphism respects the distinguished point and does not choose a group
law on the fiber.
-/

namespace CharTwo.Truncated
noncomputable section
set_option autoImplicit false
open CharTwo.Stabilizer

variable {K H : Type} [Field K] [CommRing H] [Algebra K H] [Module.Finite K H]
    (ε : H →ₐ[K] K) (hsq : ∀ x, ε x = 0 → x ^ 2 = 0)

include hsq in
theorem presentation :
    ∃ q : Model K (Module.finrank K (tangents ε)) →ₐ[K] H,
      Function.Surjective q ∧ ε.comp q = origin K (Module.finrank K (tangents ε)) := by
  obtain ⟨x, hx, hd⟩ := parameters ε
  have h := fun i => hsq (x i) (hx i)
  refine ⟨evaluate h, evaluate_surjective h (generate ε hx hd hsq), ?_⟩
  apply ext
  intro i
  rw [AlgHom.comp_apply, evaluate_coordinate, hx, origin_coordinate]

include hsq in
theorem length_le :
    Module.finrank K H ≤ 2 ^ Module.finrank K (tangents ε) := by
  let := finite K (Module.finrank K (tangents ε))
  obtain ⟨q, hq, _⟩ := presentation ε hsq
  exact (LinearMap.finrank_le_finrank_of_surjective (f := q.toLinearMap) hq).trans
    (model_bound K _)

include hsq in
theorem tangent_rank {e : ℕ} (hr : Module.finrank K H = 2 ^ e)
    (ht : Module.finrank K (tangents ε) ≤ e) : Module.finrank K (tangents ε) = e := by
  apply Nat.le_antisymm ht
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
  rw [← hr]
  exact length_le ε hsq

/-- Equality case, as a pointed algebra isomorphism from the literal
truncated polynomial quotient with exactly e variables. -/
theorem classify {e : ℕ} (hr : Module.finrank K H = 2 ^ e)
    (hsq : ∀ x, ε x = 0 → x ^ 2 = 0)
    (ht : Module.finrank K (tangents ε) ≤ e) :
    ∃ u : Model K e ≃ₐ[K] H, ε.comp u.toAlgHom = origin K e := by
  have he := tangent_rank ε hsq hr ht
  obtain ⟨q, hq, hpoint⟩ : ∃ q : Model K e →ₐ[K] H,
      Function.Surjective q ∧ ε.comp q = origin K e := by
    rw [← he]
    exact presentation ε hsq
  let := finite K e
  have hdim : Module.finrank K (Model K e) = Module.finrank K H := by
    apply Nat.le_antisymm _ (LinearMap.finrank_le_finrank_of_surjective (f := q.toLinearMap) hq)
    rw [hr]
    exact model_bound K e
  have hi : Function.Injective q.toLinearMap :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mpr hq
  exact ⟨AlgEquiv.ofBijective q ⟨hi, hq⟩, hpoint⟩

end

end CharTwo.Truncated
