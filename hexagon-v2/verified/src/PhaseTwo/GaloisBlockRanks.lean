import PhaseTwo.GaloisBlockFiniteRank
import PhaseTwo.GaloisBlockOrbit
import PhaseTwo.GaloisProjectionRank

/-! # The orbit-sum and its descended summand, over arbitrary ground fields -/

namespace PhaseTwo.GaloisBlock
noncomputable section
open CharTwo
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 560000
variable {K E R I : Type} [Field K] [Field E] [Algebra K E] [CommRing R] [Algebra K R]

namespace System
variable (s : System K E R I)


theorem pr_internal : iSupIndep (fun i => LinearMap.range (s.pr i)) ∧
    (⨆ i, LinearMap.range (s.pr i)) = ⊤ :=
  GaloisBlock.internal s.pr s.idem s.disjoint s.separate s.finite

open scoped Classical in
theorem pr_direct : DirectSum.IsInternal (fun i => LinearMap.range (s.pr i)) :=
  directSum_internal s.pr s.idem s.disjoint s.separate s.finite

theorem pr_total_rank :
    Module.rank E (E ⊗[K] R) = Cardinal.sum (fun i => Module.rank E (LinearMap.range (s.pr i))) :=
  total_rank s.pr s.idem s.disjoint s.separate s.finite

variable [FiniteDimensional K E]

theorem block_range (i : I) : LinearMap.range (s.block i) =
    (s.orbit i).sup (fun j => LinearMap.range (s.pr j)) :=
  finite_range s.pr s.idem s.disjoint _

def blockEquiv (i : I) : LinearMap.range (s.block i) ≃ₗ[E]
    ((j : s.orbit i) → LinearMap.range (s.pr j.val)) :=
  finiteEquiv s.pr s.idem s.disjoint _

theorem block_rank (i : I) : Module.rank E (LinearMap.range (s.block i)) =
    ∑ j ∈ s.orbit i, Module.rank E (LinearMap.range (s.pr j)) :=
  finite_rank s.pr s.idem s.disjoint _

theorem block_finite (i : I)
    (h : ∀ j ∈ s.orbit i, Module.Finite E (LinearMap.range (s.pr j))) :
    Module.Finite E (LinearMap.range (s.block i)) :=
  finite_finite s.pr s.idem s.disjoint _ h

theorem block_finrank (i : I)
    (h : ∀ j ∈ s.orbit i, Module.Finite E (LinearMap.range (s.pr j))) :
    Module.finrank E (LinearMap.range (s.block i)) =
      ∑ j ∈ s.orbit i, Module.finrank E (LinearMap.range (s.pr j)) :=
  finite_finrank s.pr s.idem s.disjoint _ h

variable [IsGalois K E]

theorem ground_range (i : I) : (LinearMap.range (s.ground i)).baseChange E =
    (s.orbit i).sup (fun j => LinearMap.range (s.pr j)) :=
  (GaloisProjection.ofFixed_range _ (s.block_fixed i)).trans (s.block_range i)

def groundEquiv (i : I) : E ⊗[K] LinearMap.range (s.ground i) ≃ₗ[E]
    ((j : s.orbit i) → LinearMap.range (s.pr j.val)) :=
  (GaloisProjection.rangeEquiv _ (s.block_fixed i)).trans (s.blockEquiv i)

theorem ground_rank (i : I) : Module.rank K (LinearMap.range (s.ground i)) =
    ∑ j ∈ s.orbit i, Module.rank E (LinearMap.range (s.pr j)) :=
  (GaloisProjection.ofFixed_rank _ (s.block_fixed i)).trans (s.block_rank i)

theorem ground_finite (i : I)
    (h : ∀ j ∈ s.orbit i, Module.Finite E (LinearMap.range (s.pr j))) :
    Module.Finite K (LinearMap.range (s.ground i)) := by
  let := s.block_finite i h
  exact GaloisProjection.ofFixed_finite _ (s.block_fixed i)

theorem ground_finrank (i : I)
    (h : ∀ j ∈ s.orbit i, Module.Finite E (LinearMap.range (s.pr j))) :
    Module.finrank K (LinearMap.range (s.ground i)) =
      ∑ j ∈ s.orbit i, Module.finrank E (LinearMap.range (s.pr j)) :=
  (GaloisProjection.ofFixed_finrank _ (s.block_fixed i)).trans (s.block_finrank i h)

end System
end
end PhaseTwo.GaloisBlock
