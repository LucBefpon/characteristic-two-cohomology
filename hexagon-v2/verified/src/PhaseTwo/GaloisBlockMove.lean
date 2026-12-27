import PhaseTwo.GaloisBlockSystem

/-! # Permutation of the primitive projections by Galois conjugation -/
namespace PhaseTwo.GaloisBlock
noncomputable section
open CharTwo PhaseTwo.GaloisAction
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 650000
variable {K E R I : Type} [Field K] [Field E] [Algebra K E] [CommRing R] [Algebra K R]
namespace System
variable (s : System K E R I)

theorem minimal {σ : E ≃ₐ[K] E} {i j : I}
    (h : (conjugate σ (s.pr i)).comp (s.pr j) = conjugate σ (s.pr i)) :
    conjugate σ (s.pr i) = s.pr j := by
  have unique (k : I) (hk : (s.pr k).comp (conjugate σ (s.pr i)) ≠ 0) : k = j := by
    by_contra hn
    apply s.nonzero k
    have he := congrArg (s.pr k).comp h
    change ((s.pr k).comp (conjugate σ (s.pr i))).comp (s.pr j) =
      (s.pr k).comp (conjugate σ (s.pr i)) at he
    rw [s.hit hk,s.disjoint hn] at he
    exact he.symm
  obtain ⟨k,hk⟩ := s.detected (s.conjugate_ne σ i)
  obtain rfl := unique k hk
  apply s.ext
  intro l
  by_cases hl : l = k
  · rw [hl,s.hit hk,s.idem]
  rw [s.disjoint hl]
  exact Classical.byContradiction fun hn => hl (unique l hn)

theorem permuted (σ : E ≃ₐ[K] E) (i : I) :
    ∃ j, conjugate σ (s.pr i) = s.pr j := by
  obtain ⟨j,hj⟩ := s.detected (s.conjugate_ne σ i)
  have h := congrArg (conjugate σ⁻¹) (s.hit hj)
  rw [conjugate_comp,← conjugate_mul,inv_mul_cancel,conjugate_one] at h
  have e := congrArg (conjugate σ) (s.minimal h)
  rw [← conjugate_mul,mul_inv_cancel,conjugate_one] at e
  exact ⟨j,e.symm⟩

def move (σ : E ≃ₐ[K] E) (i : I) : I := (s.permuted σ i).choose

theorem conjugate_pr (σ : E ≃ₐ[K] E) (i : I) :
    conjugate σ (s.pr i) = s.pr (s.move σ i) := (s.permuted σ i).choose_spec

theorem move_one (i : I) : s.move 1 i = i := by
  apply s.pr_injective
  rw [← s.conjugate_pr,conjugate_one]

theorem move_mul (σ τ : E ≃ₐ[K] E) (i : I) :
    s.move (σ*τ) i = s.move σ (s.move τ i) := by
  apply s.pr_injective
  rw [← s.conjugate_pr,conjugate_mul,s.conjugate_pr τ,s.conjugate_pr]

def permutation (σ : E ≃ₐ[K] E) : Equiv.Perm I where
  toFun := s.move σ
  invFun := s.move σ⁻¹
  left_inv i := by rw [← s.move_mul,inv_mul_cancel,s.move_one]
  right_inv i := by rw [← s.move_mul,mul_inv_cancel,s.move_one]

def action : (E ≃ₐ[K] E) →* Equiv.Perm I where
  toFun := s.permutation
  map_one' := Equiv.ext s.move_one
  map_mul' σ τ := Equiv.ext (s.move_mul σ τ)

end System
end
end PhaseTwo.GaloisBlock
