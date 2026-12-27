import PhaseTwo.GaloisBlockOrbit

/-! # Orthogonality before and after taking finite Galois orbits -/
namespace PhaseTwo.GaloisBlock
noncomputable section
open CharTwo PhaseTwo.GaloisAction
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 650000
variable {K E R I : Type} [Field K] [Field E] [Algebra K E] [CommRing R] [Algebra K R]
namespace System
variable (s : System K E R I)

theorem pr_square (i : I) (x : E ⊗[K] R) : s.pr i (s.pr i x) = s.pr i x :=
  LinearMap.congr_fun (s.idem i) x

theorem pr_orth {i j : I} (h : i ≠ j) (x : E ⊗[K] R) : s.pr i (s.pr j x) = 0 :=
  LinearMap.congr_fun (s.disjoint h) x

variable [FiniteDimensional K E]

theorem pr_block_of_mem {i j : I} (h : j ∈ s.orbit i) (x : E ⊗[K] R) :
    s.pr j (s.block i x) = s.pr j x := by
  rw [block,LinearMap.sum_apply,map_sum,Finset.sum_eq_single_of_mem j h,s.pr_square]
  exact fun _ _ ne => s.pr_orth ne.symm x

theorem pr_block_of_notMem {i j : I} (h : j ∉ s.orbit i) (x : E ⊗[K] R) :
    s.pr j (s.block i x) = 0 := by
  rw [block,LinearMap.sum_apply,map_sum]
  exact Finset.sum_eq_zero fun k hk => s.pr_orth (fun e : j = k => h (e.symm ▸ hk)) x

theorem block_pr_of_mem {i j : I} (h : j ∈ s.orbit i) (x : E ⊗[K] R) :
    s.block i (s.pr j x) = s.pr j x := by
  rw [block,LinearMap.sum_apply,Finset.sum_eq_single_of_mem j h,s.pr_square]
  exact fun _ _ ne => s.pr_orth ne x

theorem block_pr_of_notMem {i j : I} (h : j ∉ s.orbit i) (x : E ⊗[K] R) :
    s.block i (s.pr j x) = 0 := by
  rw [block,LinearMap.sum_apply]
  exact Finset.sum_eq_zero fun k hk => s.pr_orth (fun e : k = j => h (e ▸ hk)) x

theorem block_idem (i : I) : (s.block i).comp (s.block i) = s.block i := by
  apply LinearMap.ext
  intro x
  rw [LinearMap.comp_apply]
  apply s.separate
  intro j
  by_cases h : j ∈ s.orbit i
  · exact s.pr_block_of_mem h _
  rw [s.pr_block_of_notMem h,s.pr_block_of_notMem h]

theorem block_orth {i j : I} (h : s.orbit i ≠ s.orbit j) :
    (s.block i).comp (s.block j) = 0 := by
  apply LinearMap.ext
  intro x
  rw [LinearMap.comp_apply,block,LinearMap.sum_apply,LinearMap.zero_apply]
  exact Finset.sum_eq_zero fun _ hk => s.pr_block_of_notMem
    (fun e => h ((s.orbit_eq hk).symm.trans (s.orbit_eq e))) x

theorem block_ne (i : I) : s.block i ≠ 0 := by
  intro e
  apply s.nonzero i
  apply LinearMap.ext
  intro x
  rw [← s.pr_block_of_mem (s.member i) x,e,LinearMap.zero_apply,map_zero]

end System
end
end PhaseTwo.GaloisBlock
