import PhaseTwo.GaloisVectorSpace

/-! # Transport of fixed vectors around a Galois orbit -/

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
variable [FiniteDimensional K E]

open scoped Classical

omit [FiniteDimensional K E] in
theorem permute_unique {i : I} {σ τ : E ≃ₐ[K] E} (x : s.fixedSpace i)
    (h : s.move σ i = s.move τ i) : permute σ x.val = permute τ x.val := by
  have he : s.move (τ⁻¹*σ) i = i := by rw [s.move_mul,h,← s.move_mul,inv_mul_cancel,s.move_one]
  have ha := congrArg (permute τ) (x.property.2 _ he)
  rwa [← permute_mul,mul_inv_cancel_left] at ha

/-- Extend the translate by zero outside the orbit to permit summation over a finset. -/
def translate (i j : I) (x : s.fixedSpace i) : E ⊗[K] R :=
  if h : j ∈ s.orbit i then permute (s.mem_orbit.mp h).choose x.val else 0

theorem translate_move (σ : E ≃ₐ[K] E) (i : I) (x : s.fixedSpace i) :
    s.translate i (s.move σ i) x = permute σ x.val := by
  have h := s.move_mem σ (s.member i)
  rw [translate,dite_eq_left h]
  exact s.permute_unique x (s.mem_orbit.mp h).choose_spec

theorem translate_self (i : I) (x : s.fixedSpace i) : s.translate i i x = x.val := by
  simpa only [s.move_one,permute_one] using s.translate_move 1 i x

theorem translate_pr {i j : I} (hj : j ∈ s.orbit i) (x : s.fixedSpace i) :
    s.pr j (s.translate i j x) = s.translate i j x := by
  obtain ⟨σ,rfl⟩ := s.mem_orbit.mp hj
  rw [s.translate_move,s.move_pr,x.property.1]

theorem translate_action (σ : E ≃ₐ[K] E) {i j : I} (hj : j ∈ s.orbit i) (x : s.fixedSpace i) :
    permute σ (s.translate i j x) = s.translate i (s.move σ j) x := by
  obtain ⟨τ,rfl⟩ := s.mem_orbit.mp hj
  rw [s.translate_move,← s.move_mul,s.translate_move,permute_mul]

/-- Sum over distinct geometric labels. No factor from the order of the stabilizer appears. -/
def orbitTrace (i : I) (x : s.fixedSpace i) : E ⊗[K] R := ∑ j ∈ s.orbit i, s.translate i j x

theorem orbitTrace_fixed (i : I) (x : s.fixedSpace i) (σ : E ≃ₐ[K] E) :
    permute σ (s.orbitTrace i x) = s.orbitTrace i x := by
  rw [orbitTrace,map_sum]
  refine Finset.sum_bij (fun j _ => s.move σ j) (fun _ hj => s.move_mem σ hj)
    (fun _ _ _ _ h => (s.permutation σ).injective h) ?_ (fun _ hj => s.translate_action σ hj x)
  intro j hj
  exact ⟨s.move σ⁻¹ j,s.move_mem σ⁻¹ hj,by rw [← s.move_mul,mul_inv_cancel,s.move_one]⟩

theorem orbitTrace_pr (i : I) (x : s.fixedSpace i) : s.pr i (s.orbitTrace i x) = x.val := by
  rw [orbitTrace,map_sum,Finset.sum_eq_single_of_mem i (s.member i),s.translate_self,x.property.1]
  intro j hj h
  rw [← s.translate_pr hj x,s.pr_orth h.symm]

theorem orbitTrace_block (i : I) (x : s.fixedSpace i) :
    s.block i (s.orbitTrace i x) = s.orbitTrace i x := by
  rw [orbitTrace,map_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [← s.translate_pr hj x,s.block_pr_of_mem hj]

end System
end
end PhaseTwo.GaloisBlock
