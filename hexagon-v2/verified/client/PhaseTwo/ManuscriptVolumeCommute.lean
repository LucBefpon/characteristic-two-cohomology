import PhaseTwo.ManuscriptVolumeBasis

/-!
# The partials commute and have square zero
-/
namespace PhaseTwo.ManuscriptVolume
noncomputable section
open CharTwo CharTwo.Jacobson Module
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 880000
set_option synthInstance.maxHeartbeats 180000

variable {ι K E : Type} [Field K] [Field E] [Algebra K E]
    {s t : ι → E} {d e : ι → E →ₗ[K] E}

variable [Fintype ι]

namespace Dual

theorem square (h : Dual s d) (hd : finrank K E = 2 ^ Fintype.card ι)
    (i : ι) (x : E) : d i (d i x) = 0 := by
  suffices (d i).comp (d i) = 0 from DFunLike.congr_fun this x
  apply h.test hd
  intro I
  rw [LinearMap.comp_apply,LinearMap.zero_apply]
  by_cases hi : i ∈ I
  · rw [h.present hi,h.missing (Finset.notMem_erase _ _)]
  rw [h.missing hi,map_zero]

omit [Fintype ι] in
theorem double (h : Dual s d) {I : Finset ι} {i j : ι} (hi : i ∉ I) :
    d i (d j (mono s I)) = 0 := by
  by_cases hj : j ∈ I
  · rw [h.present hj,h.missing (fun he => hi (Finset.mem_of_mem_erase he))]
  rw [h.missing hj,map_zero]

theorem commute (h : Dual s d) (hd : finrank K E = 2 ^ Fintype.card ι)
    (i j : ι) (x : E) : d i (d j x) = d j (d i x) := by
  suffices (d i).comp (d j) = (d j).comp (d i) from DFunLike.congr_fun this x
  apply h.test hd
  intro I
  rw [LinearMap.comp_apply,LinearMap.comp_apply]
  by_cases hi : i ∈ I
  · by_cases hj : j ∈ I
    · by_cases he : i = j
      · rw [he]
      rw [h.present hi,h.present hj,h.present (Finset.mem_erase.mpr ⟨he,hi⟩),
        h.present (Finset.mem_erase.mpr ⟨Ne.symm he,hj⟩),Finset.erase_right_comm]
    rw [h.double hj,h.missing hj,map_zero]
  rw [h.double hi,h.missing hi,map_zero]

theorem scalar (h : Dual s d) (hd : finrank K E = 2 ^ Fintype.card ι)
    (x : E) : top d x ∈ Set.range (algebraMap K E) := by
  have hx : x ∈ Submodule.span K (Set.range (mono s)) := by rw [h.span hd];exact Submodule.mem_top
  change top d x ∈ LinearMap.range (Algebra.linearMap K E)
  induction hx using Submodule.span_induction with
  | mem _ hy =>
    obtain ⟨I,rfl⟩ := hy
    rw [h.top_mono]
    split
    · exact ⟨1,map_one (algebraMap K E)⟩
    exact Submodule.zero_mem _
  | zero => rw [map_zero];exact Submodule.zero_mem _
  | add _ _ _ _ h₁ h₂ => rw [map_add];exact Submodule.add_mem _ h₁ h₂
  | smul _ _ _ h => rw [map_smul];exact Submodule.smul_mem _ _ h

end Dual

end
end PhaseTwo.ManuscriptVolume
