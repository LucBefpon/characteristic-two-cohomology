import PhaseTwo.GaloisActionAlgebra

/-!
# Intrinsic projections on a scalar extension

Only a finite number of the projections are nonzero on any vector. The
diagonal condition concerns their conjugates and need only be proved
inside the algebra of equivariant endomorphisms preserving height.
-/
namespace PhaseTwo.GaloisBlock
noncomputable section
open CharTwo PhaseTwo.GaloisAction
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 650000
variable {K E R I : Type} [Field K] [Field E] [Algebra K E] [CommRing R] [Algebra K R]

structure System (K E R I : Type) [Field K] [Field E] [Algebra K E] [CommRing R] [Algebra K R] where
  pr : I → Module.End E (E ⊗[K] R)
  idem : ∀ i, (pr i).comp (pr i) = pr i
  disjoint : ∀ {i j}, i ≠ j → (pr i).comp (pr j) = 0
  nonzero : ∀ i, pr i ≠ 0
  separate : ∀ {x y}, (∀ i, pr i x = pr i y) → x = y
  finite : ∀ x, (Function.support fun i => pr i x).Finite
  diagonal : ∀ (σ : E ≃ₐ[K] E) i j,
    ∃ c : E, (pr j).comp (conjugate σ (pr i)) = c • pr j

namespace System
variable (s : System K E R I)

theorem pr_injective : Function.Injective s.pr := by
  intro i j h
  by_contra hn
  have he := s.disjoint hn
  rw [← h,s.idem] at he
  exact s.nonzero i he

theorem ext {T U : Module.End E (E ⊗[K] R)} (h : ∀ i, (s.pr i).comp T = (s.pr i).comp U) :
    T = U := by
  apply LinearMap.ext
  intro x
  exact s.separate fun i => LinearMap.congr_fun (h i) x

theorem detected {T : Module.End E (E ⊗[K] R)} (h : T ≠ 0) : ∃ i, (s.pr i).comp T ≠ 0 := by
  by_contra! hc
  exact h (s.ext fun i => (hc i).trans (LinearMap.comp_zero _).symm)

theorem conjugate_ne (σ : E ≃ₐ[K] E) (i : I) : conjugate σ (s.pr i) ≠ 0 :=
  fun h => s.nonzero i (conjugate_injective σ (h.trans (conjugate_zero σ).symm))

theorem conjugate_idem (σ : E ≃ₐ[K] E) (i : I) :
    (conjugate σ (s.pr i)).comp (conjugate σ (s.pr i)) = conjugate σ (s.pr i) := by
  rw [← conjugate_comp,s.idem]

theorem hit {σ : E ≃ₐ[K] E} {i j : I} (h : (s.pr j).comp (conjugate σ (s.pr i)) ≠ 0) :
    (s.pr j).comp (conjugate σ (s.pr i)) = s.pr j := by
  obtain ⟨c,hc⟩ := s.diagonal σ i j
  let T := conjugate σ (s.pr i)
  have hn : c ≠ 0 := by
    intro hz
    exact h (by rw [hc,hz,zero_smul])
  apply LinearMap.ext
  intro x
  have e (z) : s.pr j (T z) = c • s.pr j z := LinearMap.congr_fun hc z
  apply smul_right_injective _ hn
  change c • s.pr j (T x) = c • s.pr j x
  rw [← e,← e]
  exact congrArg (s.pr j) (LinearMap.congr_fun (s.conjugate_idem σ i) x)

end System
end
end PhaseTwo.GaloisBlock
