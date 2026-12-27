import PhaseTwo.GaloisBlockAddition
import PhaseTwo.GaloisBlockPiece

/-! # Galois-conjugate labels have equal dimensions, including infinite cardinal ranks -/

namespace PhaseTwo.GaloisBlock
noncomputable section
open CharTwo
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 560000
variable {K E R I : Type} [Field K] [Field E] [Algebra K E] [CommRing R] [Algebra K R]

namespace System
variable (s : System K E R I)
open GaloisAction


def moveEquiv (σ : E ≃ₐ[K] E) (i : I) :
    LinearMap.range (s.pr i) ≃+ LinearMap.range (s.pr (s.move σ i)) where
  toFun x := ⟨permute σ x.val,by
    obtain ⟨t,ht⟩ := x.property
    exact ⟨permute σ t,(s.move_pr σ i t).trans (congrArg (permute σ) ht)⟩⟩
  invFun y := ⟨permute σ.symm y.val,by
    obtain ⟨t,ht⟩ := y.property
    refine ⟨permute σ.symm t,?_⟩
    rw [← ht,← s.move_pr,show σ.symm = σ⁻¹ from rfl,← s.move_mul,inv_mul_cancel,s.move_one]⟩
  left_inv x := Subtype.ext (symm_permute σ x.val)
  right_inv y := Subtype.ext (permute_symm σ y.val)
  map_add' x y := Subtype.ext (map_add (permute σ) x.val y.val)

theorem moveEquiv_smul (σ : E ≃ₐ[K] E) (i : I) (c : E) (x : LinearMap.range (s.pr i)) :
    s.moveEquiv σ i (c • x) = σ c • s.moveEquiv σ i x :=
  Subtype.ext (permute_smul σ c x.val)

theorem move_rank (σ : E ≃ₐ[K] E) (i : I) :
    Module.rank E (LinearMap.range (s.pr (s.move σ i))) =
      Module.rank E (LinearMap.range (s.pr i)) :=
  (rank_eq_of_equiv_equiv σ (s.moveEquiv σ i) σ.bijective (s.moveEquiv_smul σ i)).symm

theorem move_finrank (σ : E ≃ₐ[K] E) (i : I) :
    Module.finrank E (LinearMap.range (s.pr (s.move σ i))) =
      Module.finrank E (LinearMap.range (s.pr i)) :=
  congrArg Cardinal.toNat (s.move_rank σ i)

variable [FiniteDimensional K E]

theorem orbit_finite (i : I) (h : Module.Finite E (LinearMap.range (s.pr i))) :
    ∀ j ∈ s.orbit i, Module.Finite E (LinearMap.range (s.pr j)) := by
  intro j hj
  obtain ⟨σ,rfl⟩ := s.mem_orbit.mp hj
  exact Module.finite_of_rank_eq_nat ((s.move_rank σ i).trans (Module.finrank_eq_rank E _).symm)

theorem block_rank_eq (i : I) :
    Module.rank E (LinearMap.range (s.block i)) =
      (s.orbit i).card * Module.rank E (LinearMap.range (s.pr i)) := by
  rw [s.block_rank,← nsmul_eq_mul,← Finset.sum_const]
  refine Finset.sum_congr rfl fun j hj => ?_
  obtain ⟨σ,rfl⟩ := s.mem_orbit.mp hj
  exact s.move_rank σ i

theorem block_finrank_eq (i : I) (h : Module.Finite E (LinearMap.range (s.pr i))) :
    Module.finrank E (LinearMap.range (s.block i)) =
      (s.orbit i).card * Module.finrank E (LinearMap.range (s.pr i)) := by
  rw [s.block_finrank i (s.orbit_finite i h),← smul_eq_mul,← Finset.sum_const]
  refine Finset.sum_congr rfl fun j hj => ?_
  obtain ⟨σ,rfl⟩ := s.mem_orbit.mp hj
  exact s.move_finrank σ i

variable [IsGalois K E]

theorem ground_rank_eq (i : I) :
    Module.rank K (LinearMap.range (s.ground i)) =
      (s.orbit i).card * Module.rank E (LinearMap.range (s.pr i)) :=
  (GaloisProjection.ofFixed_rank _ (s.block_fixed i)).trans (s.block_rank_eq i)

theorem ground_finrank_eq (i : I) (h : Module.Finite E (LinearMap.range (s.pr i))) :
    Module.finrank K (LinearMap.range (s.ground i)) =
      (s.orbit i).card * Module.finrank E (LinearMap.range (s.pr i)) :=
  (GaloisProjection.ofFixed_finrank _ (s.block_fixed i)).trans (s.block_finrank_eq i h)

end System
end
end PhaseTwo.GaloisBlock
