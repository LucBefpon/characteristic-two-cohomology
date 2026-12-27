import PhaseTwo.GaloisBlockSystem
import Mathlib.Algebra.DirectSum.Module

/-! # A pointwise finite family of orthogonal projectors is an internal direct sum -/

namespace PhaseTwo.GaloisBlock
noncomputable section
open CharTwo CharTwo.AffineGroup
open scoped TensorProduct Classical
set_option autoImplicit false
set_option maxHeartbeats 560000
variable {K M I : Type} [Field K] [AddCommGroup M] [Module K M]
    (p : I → Module.End K M)
    (idem : ∀ i, (p i).comp (p i) = p i)
    (orth : ∀ {i j}, i ≠ j → (p i).comp (p j) = 0)
    (sep : ∀ {x y}, (∀ i, p i x = p i y) → x = y)
    (fin : ∀ x, (Function.support fun i => p i x).Finite)


include idem orth

theorem independent : iSupIndep (fun i => LinearMap.range (p i)) := by
  intro i
  have he : (⨆ j, ⨆ _ : j ≠ i, LinearMap.range (p j)) ≤ LinearMap.ker (p i) := by
    refine iSup_le fun j => iSup_le fun hj => ?_
    rintro _ ⟨x,rfl⟩
    exact LinearMap.mem_ker.mpr (LinearMap.congr_fun (orth hj.symm) x)
  apply Submodule.disjoint_def.mpr
  rintro _ ⟨x,rfl⟩ hx
  exact (LinearMap.congr_fun (idem i) x).symm.trans (LinearMap.mem_ker.mp (he hx))

include sep

theorem reconstruct (x : M) {S : Finset I}
    (hx : ∀ i, p i x ≠ 0 → i ∈ S) :
    ∑ i ∈ S, p i x = x := by
  apply sep
  intro i
  rw [map_sum,Finset.sum_eq_single i]
  · exact LinearMap.congr_fun (idem i) x
  · exact fun j _ h => LinearMap.congr_fun (orth h.symm) x
  intro hi
  rw [show p i x = 0 from by exact Classical.byContradiction (fun h => hi (hx i h)),map_zero]

include fin

theorem internal :
    iSupIndep (fun i => LinearMap.range (p i)) ∧ (⨆ i, LinearMap.range (p i)) = ⊤ := by
  refine ⟨independent p idem orth,top_unique fun x _ => ?_⟩
  have hx := reconstruct p idem orth sep x (S := (fin x).toFinset)
    (fun _ hi => (Set.Finite.mem_toFinset (fin x)).mpr hi)
  rw [← hx]
  exact Submodule.sum_mem _ (fun i _ => (le_iSup (fun j => LinearMap.range (p j)) i) ⟨x,rfl⟩)

theorem directSum_internal : DirectSum.IsInternal (fun i => LinearMap.range (p i)) :=
  (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).mpr (internal p idem orth sep fin)
end
end PhaseTwo.GaloisBlock
