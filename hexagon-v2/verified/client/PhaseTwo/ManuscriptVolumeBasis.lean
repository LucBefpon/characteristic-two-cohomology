import PhaseTwo.ManuscriptVolumeDual

/-!
# A basis and the functional extracting its top coefficient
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

def top (d : ι → E →ₗ[K] E) := run d Finset.univ.toList

namespace Dual

theorem independent (h : Dual s d) : LinearIndependent K (mono s) := by
  apply Fintype.linearIndependent_iff.mpr
  intro c he I
  by_contra hi
  let S := Finset.univ.filter fun J => c J ≠ 0
  obtain ⟨J,hJ,hmax⟩ := Finset.exists_max_image S Finset.card ⟨I,Finset.mem_filter.mpr
    ⟨Finset.mem_univ _,hi⟩⟩
  have hh := congrArg (run d J.toList) he
  rw [map_zero,map_sum,Finset.sum_eq_single J] at hh
  · rw [map_smul,h.extract J.nodup_toList,Finset.toList_toFinset,ite_eq_left (Finset.Subset.refl _),
      Finset.sdiff_self,show mono s ∅ = 1 by simp [mono],Algebra.smul_def,mul_one] at hh
    exact (Finset.mem_filter.mp hJ).2 ((algebraMap K E).injective (hh.trans (map_zero _).symm))
  · intro U hU hu
    by_cases h₀ : c U = 0
    · rw [h₀,zero_smul,map_zero]
    have hn : ¬ J ⊆ U := fun hh =>
      hu (Finset.eq_of_subset_of_card_le hh (hmax _ (Finset.mem_filter.mpr ⟨hU,h₀⟩))).symm
    rw [map_smul,h.extract J.nodup_toList,Finset.toList_toFinset,ite_eq_right hn,smul_zero]
  exact fun hn => (hn (Finset.mem_univ _)).elim

theorem span (h : Dual s d) (hd : finrank K E = 2 ^ Fintype.card ι) :
    Submodule.span K (Set.range (mono s)) = ⊤ :=
  h.independent.span_eq_top_of_card_eq_finrank (Fintype.card_finset.trans hd.symm)

theorem test (h : Dual s d) (hd : finrank K E = 2 ^ Fintype.card ι)
    (u v : E →ₗ[K] E) (hf : ∀ I, u (mono s I) = v (mono s I)) : u = v := by
  apply LinearMap.ext
  intro x
  have hx : x ∈ Submodule.span K (Set.range (mono s)) := by rw [h.span hd];exact Submodule.mem_top
  induction hx using Submodule.span_induction with
  | mem _ hy => obtain ⟨I,rfl⟩ := hy;exact hf I
  | zero => rw [map_zero,map_zero]
  | add _ _ _ _ h₁ h₂ => rw [map_add,map_add,h₁,h₂]
  | smul _ _ _ h => rw [map_smul,map_smul,h]

theorem top_mono (h : Dual s d) (I : Finset ι) :
    top d (mono s I) = if I = Finset.univ then 1 else 0 := by
  rw [top,h.extract Finset.univ.nodup_toList,Finset.toList_toFinset]
  simp [mono, show I \ Finset.univ = ∅ from Finset.sdiff_eq_empty_iff_subset.mpr (Finset.subset_univ _)]

theorem equals_top (h : Dual s d) (hd : finrank K E = 2 ^ Fintype.card ι)
    {l : List ι} (hl : l.Nodup) (he : l.toFinset = Finset.univ) : run d l = top d := by
  apply h.test hd
  intro I
  rw [h.extract hl,he,h.top_mono]
  simp [mono, show I \ Finset.univ = ∅ from Finset.sdiff_eq_empty_iff_subset.mpr (Finset.subset_univ _)]

end Dual

end
end PhaseTwo.ManuscriptVolume
