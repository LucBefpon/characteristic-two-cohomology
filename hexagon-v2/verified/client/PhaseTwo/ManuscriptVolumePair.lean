import PhaseTwo.ManuscriptVolumeConnect

/-!
# Complementary squarefree products and the relative duality pairing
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

theorem first (h : Dual s d) (hd : finrank K E = 2 ^ Fintype.card ι)
    {z : E} {i : ι} (hz : d i z = 0) : top d z = 0 := by
  let l := (Finset.univ.erase i).toList
  have hl : (i :: l).Nodup := List.nodup_cons.mpr ⟨by simp [l],Finset.nodup_toList _⟩
  have hu : (i :: l).toFinset = Finset.univ := by
    simp only [l,List.toFinset_cons,Finset.toList_toFinset,Finset.insert_erase (Finset.mem_univ _)]
  rw [←h.equals_top hd hl hu,run,LinearMap.comp_apply,hz,map_zero]

theorem pairing [CharP E 2] (h : Dual s d) (hd : finrank K E = 2 ^ Fintype.card ι)
    (I J : Finset ι) :
    top d (mono s (Finset.univ \ I) * mono s J) = if I = J then 1 else 0 := by
  by_cases he : I = J
  · subst J
    rw [ite_eq_left rfl]
    have hh : mono s (Finset.univ \ I) * mono s I = mono s Finset.univ :=
      Finset.prod_sdiff (Finset.subset_univ I)
    rw [hh,h.top_mono,ite_eq_left rfl]
  rw [ite_eq_right he]
  by_cases hs : I ⊆ J
  · obtain ⟨i,hj,hi⟩ := Finset.not_subset.mp (fun h => he (Finset.Subset.antisymm hs h))
    have hc := Finset.mem_sdiff.mpr ⟨Finset.mem_univ i,hi⟩
    refine h.first hd (i := i) ?_
    rw [h.product,h.present hc,h.present hj]
    have h₁ : mono s (Finset.univ \ I) = s i * mono s ((Finset.univ \ I).erase i) :=
      (Finset.mul_prod_erase _ _ hc).symm
    have h₂ : mono s J = s i * mono s (J.erase i) := (Finset.mul_prod_erase _ _ hj).symm
    rw [h₁,h₂,mul_left_comm,← mul_assoc,CharTwo.add_self_eq_zero]
  obtain ⟨i,hi,hj⟩ := Finset.not_subset.mp hs
  refine h.first hd (i := i) ?_
  have hc : i ∉ Finset.univ \ I := by simp [hi]
  rw [h.product,h.missing hc,h.missing hj,mul_zero,zero_mul,add_zero]

end Dual

end
end PhaseTwo.ManuscriptVolume
