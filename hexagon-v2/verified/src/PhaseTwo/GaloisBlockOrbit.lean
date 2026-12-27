import PhaseTwo.GaloisBlockMove
import PhaseTwo.GaloisProjectionFixed

/-! # Finite orbits of projections and their invariant sums -/
namespace PhaseTwo.GaloisBlock
noncomputable section
open CharTwo PhaseTwo.GaloisAction
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 650000
variable {K E R I : Type} [Field K] [Field E] [Algebra K E] [CommRing R] [Algebra K R]
namespace System
variable (s : System K E R I)
variable [FiniteDimensional K E]

def orbit (i : I) : Finset I :=
  (Set.finite_range fun σ : E ≃ₐ[K] E => s.move σ i).toFinset

theorem mem_orbit {i j : I} : j ∈ s.orbit i ↔ ∃ σ, s.move σ i = j :=
  Set.Finite.mem_toFinset _

theorem member (i : I) : i ∈ s.orbit i := s.mem_orbit.mpr ⟨1,s.move_one i⟩

theorem orbit_eq {i j : I} (h : j ∈ s.orbit i) : s.orbit j = s.orbit i := by
  obtain ⟨σ,rfl⟩ := s.mem_orbit.mp h
  ext k
  rw [s.mem_orbit,s.mem_orbit]
  constructor
  · rintro ⟨τ,rfl⟩
    exact ⟨τ*σ,s.move_mul _ _ _⟩
  rintro ⟨τ,rfl⟩
  exact ⟨τ*σ⁻¹,by rw [← s.move_mul,inv_mul_cancel_right]⟩

theorem orbit_iff {i j : I} : j ∈ s.orbit i ↔ s.orbit j = s.orbit i :=
  ⟨s.orbit_eq,fun h => h ▸ s.member j⟩

theorem move_mem (σ : E ≃ₐ[K] E) {i j : I} (h : j ∈ s.orbit i) : s.move σ j ∈ s.orbit i := by
  rw [← s.orbit_eq h]
  exact s.mem_orbit.mpr ⟨σ,rfl⟩

def block (i : I) : Module.End E (E ⊗[K] R) :=
  ∑ j ∈ s.orbit i, s.pr j

theorem block_fixed (i : I) (σ : E ≃ₐ[K] E) : conjugate σ (s.block i) = s.block i := by
  rw [block,conjugate_sum]
  refine Finset.sum_bij (fun j _ => s.move σ j) (fun _ h => s.move_mem σ h)
    (fun _ _ _ _ h => (s.permutation σ).injective h) ?_ (fun j _ => s.conjugate_pr σ j)
  intro j hj
  exact ⟨s.move σ⁻¹ j,s.move_mem σ⁻¹ hj,by rw [← s.move_mul,mul_inv_cancel,s.move_one]⟩

variable [IsGalois K E]

def ground (i : I) : Module.End K R :=
  GaloisProjection.ofFixed (s.block i) (s.block_fixed i)

theorem ground_base (i : I) : (s.ground i).baseChange E = s.block i :=
  GaloisProjection.ofFixed_base _ _

theorem ground_tmul (i : I) (x : R) :
    s.block i ((1:E) ⊗ₜ[K] x) = (1:E) ⊗ₜ[K] s.ground i x :=
  (GaloisProjection.ofFixed_one _ (s.block_fixed i) x).symm

end System
end
end PhaseTwo.GaloisBlock
