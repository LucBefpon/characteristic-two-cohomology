import PhaseTwo.CanonicalDegrees

/-!
# Compatibility follows from preservation of homogeneous elements

No second hypothesis on the coefficient maps is needed when the two
indexed algebras come with internal direct-sum gradings.
-/
namespace PhaseTwo.CanonicalField
noncomputable section
open CharTwo CharTwo.Canonical CharTwo.Bar
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 700000

variable {K L R S : Type} [Field K] [Field L] [Algebra K L]
    [CommRing R] [Algebra K R] [CommRing S] [Algebra L S]
    {e : R →+* S} {h : Scalar.Extends K L e}
variable {U : IndexedAlgebra K R ℤ} {V : IndexedAlgebra L S ℤ}
    {n m : ℕ} {i j : ℤ}
variable (p : Compatible h U V)


theorem Compatible.of_base (h : Scalar.Extends K L e) (I : Internal U) (J : Internal V)
    (he : ∀ {j : ℤ} {a}, a ∈ U.space j → e a ∈ V.space j) : Compatible h U V := by
  refine ⟨he,?_⟩
  intro u j b hb
  have hp (a : R) : J.proj j (e a) = e (I.proj j a) := by
    obtain ⟨t,ht⟩ := I.decompose a
    rw [← ht,map_sum,map_sum,map_sum,map_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [J.on_pure (he (I.homogeneous k a)),I.on_pure (I.homogeneous k a)]
    split
    · rfl
    exact (map_zero _).symm
  obtain ⟨s,hs⟩ := h.expand b
  have hx : h.part u (J.proj j b) = I.proj j (h.part u b) := by
    rw [← hs,map_sum,map_sum,map_sum,map_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [J.smul,hp,h.part_smul,h.part_smul,I.smul]
  rw [J.fixed hb] at hx
  rw [hx]
  exact I.homogeneous j _

end
end PhaseTwo.CanonicalField
