import PhaseTwo.ManuscriptVolumeCommute

/-!
# The change formula when one coordinate is replaced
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

variable [Fintype ι] {i : ι}

namespace Dual

theorem chain (h : Dual s d) (h' : Dual t e) (hd : finrank K E = 2 ^ Fintype.card ι)
    (he : ∀ j, j ≠ i → t j = s j)
    (m : ι) (z : E) : d m z = (if m = i then (0 : E →ₗ[K] E) else e m) z +
      d m (t i) * e i z := by
  let f := if m = i then (0 : E →ₗ[K] E) else e m
  have hp (x y : E) : f (x*y) = f x * y + x * f y := by
    unfold f
    split
    · simp
    exact h'.product m _ _
  have ht (j : ι) : d m (t j) = f (t j) + d m (t i) * e i (t j) := by
    by_cases hj : j = i
    · subst j
      have hh : f (t i) = 0 := by
        unfold f
        split
        · rfl
        next hm => exact h'.other m i hm
      rw [hh,h'.self,zero_add,mul_one]
    rw [h'.other i j (Ne.symm hj),mul_zero,add_zero]
    unfold f
    split
    next hm => rw [he j hj,h.other _ _ (hm ▸ Ne.symm hj)];rfl
    by_cases hmj : m = j
    · subst m
      rw [h'.self,he j hj,h.self]
    rw [h'.other _ _ hmj,he _ hj,h.other _ _ hmj]
  suffices d m = f + d m (t i) • e i from DFunLike.congr_fun this z
  apply h'.test hd
  intro I
  change d m (mono t I) = f (mono t I) + d m (t i) * e i (mono t I)
  induction I using Finset.induction_on with
  | empty =>
    have hf : f 1 = 0 := by
      unfold f
      split
      · rfl
      exact h'.one _
    rw [show mono t ∅ = 1 by simp [mono],h.one,h'.one,hf,mul_zero,add_zero]
  | @insert j I hj ih =>
    rw [show mono t (insert j I) = t j * mono t I from Finset.prod_insert hj,
      h.product,hp,h'.product,ht,ih]
    ring

end Dual

end
end PhaseTwo.ManuscriptVolume
