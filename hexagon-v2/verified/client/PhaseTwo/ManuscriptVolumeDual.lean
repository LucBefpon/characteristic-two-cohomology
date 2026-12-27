import PhaseTwo.ManuscriptEmbeddingModelAll

/-!
# Squarefree products in a purely inseparable extension of exponent one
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

structure Dual (s : ι → E) (d : ι → E →ₗ[K] E) : Prop where
  product : ∀ i x y, d i (x * y) = d i x * y + x * d i y
  self : ∀ i, d i (s i) = 1
  other : ∀ i j, i ≠ j → d i (s j) = 0

def mono (s : ι → E) (I : Finset ι) := ∏ i ∈ I, s i

def run (d : ι → E →ₗ[K] E) : List ι → E →ₗ[K] E
  | [] => LinearMap.id
  | i :: l => (run d l).comp (d i)

namespace Dual

theorem one (h : Dual s d) (i : ι) : d i 1 = 0 := by
  have he := h.product i 1 1
  rw [one_mul,one_mul,mul_one] at he
  exact (add_eq_left.mp he.symm)

theorem missing (h : Dual s d) {i : ι} {I : Finset ι} (hi : i ∉ I) :
    d i (mono s I) = 0 := by
  induction I using Finset.induction_on with
  | empty => simpa [mono] using h.one i
  | @insert j I hj ih =>
    obtain ⟨hne,h'⟩ := not_or.mp (mt Finset.mem_insert.mpr hi)
    rw [show mono s (insert j I) = s j * mono s I from Finset.prod_insert hj,
      h.product,h.other _ _ hne,ih h',zero_mul,mul_zero,add_zero]

theorem present (h : Dual s d) {i : ι} {I : Finset ι} (hi : i ∈ I) :
    d i (mono s I) = mono s (I.erase i) := by
  have he : mono s I = s i * mono s (I.erase i) := (Finset.mul_prod_erase I s hi).symm
  rw [he,h.product,h.self,h.missing (Finset.notMem_erase _ _),one_mul,mul_zero,add_zero]

theorem extract (h : Dual s d) {l : List ι} (hl : l.Nodup) (I : Finset ι) :
    run d l (mono s I) = if l.toFinset ⊆ I then mono s (I \ l.toFinset) else 0 := by
  induction l generalizing I with
  | nil => simp [run]
  | cons i l ih =>
    obtain ⟨hi,hl⟩ := List.nodup_cons.mp hl
    rw [run,LinearMap.comp_apply,List.toFinset_cons]
    by_cases hm : i ∈ I
    · rw [h.present hm,ih hl]
      have h₁ : l.toFinset ⊆ I.erase i ↔ insert i l.toFinset ⊆ I := by
        rw [Finset.insert_subset_iff,and_iff_right hm]
        exact ⟨fun h _ hj => (Finset.mem_erase.mp (h hj)).2,fun h _ hj =>
          Finset.mem_erase.mpr ⟨fun he => hi (List.mem_toFinset.mp (he ▸ hj)),h hj⟩⟩
      have h₂ : (I.erase i) \ l.toFinset = I \ insert i l.toFinset := by
        ext j
        simp only [Finset.mem_sdiff,Finset.mem_erase,Finset.mem_insert]
        tauto
      simp only [h₁,h₂]
    rw [h.missing hm,map_zero,ite_eq_right (fun hs => hm (hs (Finset.mem_insert_self ..)))]

end Dual

end
end PhaseTwo.ManuscriptVolume
