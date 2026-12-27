import PhaseTwo.OrbitFieldSplitIndependent

/-! # Base change for inverse images under a Frobenius-semilinear ring map -/

namespace PhaseTwo.OrbitFieldSplit
noncomputable section
open CharTwo
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 600000
variable {K E : Type} [Field K] [Field E] [Algebra K E]
variable {R B U D : Type} [CommRing R] [Algebra K R] [CommRing B] [Algebra K B]
    [CommRing U] [Algebra E U] [CommRing D] [Algebra E D]
    {i : R →+* U} {j : B →+* D}

/-- Although g is semilinear, extension of scalars still commutes with
inverse images of arbitrary ideals if the coefficient squares are independent. -/
theorem SquareIndependent.map_comap (h : SquareIndependent K E)
    (v : Scalar.Extends K E i) (w : Scalar.Extends K E j)
    (f : R →+* B) (g : U →+* D) (he : ∀ b, g (i b) = j (f b))
    (hs : ∀ c, g (algebraMap E U c) = algebraMap E D c ^ 2) (I : Ideal B) :
    (I.comap f).map i = (I.map j).comap g := by
  apply le_antisymm
  · apply Ideal.map_le_iff_le_comap.mpr
    intro x hx
    change g (i x) ∈ I.map j
    rw [he]
    exact Ideal.mem_map_of_mem _ hx
  intro x hx
  let a (k : Scalar.Idx K E) := v.part ((Scalar.basis K E).coord k) x
  obtain ⟨s,hx'⟩ := v.expand x
  change ∑ k ∈ s, Scalar.basis K E k • i (a k) = x at hx'
  change g x ∈ I.map j at hx
  have hv : (∑ k ∈ s, (Scalar.basis K E k)^2 • j (f (a k))) ∈ I.map j := by
    rw [← hx',map_sum] at hx
    simpa only [Algebra.smul_def,map_mul,hs,he,map_pow] using hx
  rw [← hx']
  refine Ideal.sum_mem _ fun k hk => ?_
  rw [Algebra.smul_def]
  apply Ideal.mul_mem_left
  exact Ideal.mem_map_of_mem _ (show a k ∈ I.comap f from h.sum_mem w I s (fun l => f (a l)) hv hk)

theorem map_comap [CharP K 2] [Algebra.IsSeparable K E]
    (v : Scalar.Extends K E i) (w : Scalar.Extends K E j)
    (f : R →+* B) (g : U →+* D) (he : ∀ b, g (i b) = j (f b))
    (hs : ∀ c, g (algebraMap E U c) = algebraMap E D c ^ 2) (I : Ideal B) :
    (I.comap f).map i = (I.map j).comap g :=
  (square_independent K E).map_comap v w f g he hs I
end
end PhaseTwo.OrbitFieldSplit
