import PhaseTwo.GaloisCommutantSelect
import PhaseTwo.GaloisBlockInternal

/-! # Ground projections and tests on individual orbit summands -/
namespace PhaseTwo.GaloisBlock.System
noncomputable section
open CharTwo PhaseTwo.GaloisAction
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 600000
variable {K E R I : Type} [Field K] [Field E] [Algebra K E] [CommRing R] [Algebra K R]
    (s : System K E R I)

variable [FiniteDimensional K E] [IsGalois K E]
open scoped Classical

theorem select_singleton (a : s.Index) : s.select {a} = s.projection a := by
  obtain ⟨j,rfl⟩ := s.index_onto a
  apply GaloisProjection.base_injective E
  rw [s.projection_index,s.ground_base]
  apply s.ext
  intro i
  rw [s.select_pr,Set.mem_singleton_iff,s.index_iff]
  split
  · next h => exact LinearMap.ext fun x => (s.pr_block_of_mem h x).symm
  next h => exact LinearMap.ext fun x => (s.pr_block_of_notMem h x).symm

theorem select_projection (U : Set s.Index) (a : s.Index) :
    (s.select U).comp (s.projection a) = if a ∈ U then s.projection a else 0 := by
  rw [← s.select_singleton,s.select_inter]
  split
  · next h =>
      rw [Set.inter_eq_self_of_subset_right (Set.singleton_subset_iff.mpr h)]
  next h =>
    rw [show U ∩ {a} = ∅ from by ext b; simp; rintro hb rfl; exact h hb,s.select_empty]

theorem projection_select (a : s.Index) (U : Set s.Index) :
    (s.projection a).comp (s.select U) = if a ∈ U then s.projection a else 0 := by
  rw [← s.select_projection,← s.select_singleton,s.select_inter,s.select_inter,Set.inter_comm]

theorem projection_test {T U : Module.End K R}
    (h : ∀ a : s.Index, T.comp (s.projection a) = U.comp (s.projection a)) : T = U := by
  have hp (i : I) : (T.baseChange E).comp (s.block i) = (U.baseChange E).comp (s.block i) := by
    rw [← s.ground_base,← s.projection_index,← LinearMap.baseChange_comp,
      ← LinearMap.baseChange_comp,h]
  apply GaloisProjection.base_injective E
  apply LinearMap.ext
  intro x
  have ht := reconstruct s.pr s.idem s.disjoint s.separate x (S := (s.finite x).toFinset)
    (fun _ hi => (Set.Finite.mem_toFinset (s.finite x)).mpr hi)
  rw [← ht,map_sum,map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have he := LinearMap.congr_fun (hp i) (s.pr i x)
  rwa [LinearMap.comp_apply,LinearMap.comp_apply,s.block_pr_of_mem (s.member i)] at he

variable {C : Subalgebra K (Module.End K R)} (hC : s.Commutant C)
include hC

theorem projection_mem (a : s.Index) : s.projection a ∈ C := by
  rw [← s.select_singleton]
  exact s.scalar_mem hC _

theorem select_mem (U : Set s.Index) : s.select U ∈ C := s.scalar_mem hC _

end
end PhaseTwo.GaloisBlock.System
