import PhaseTwo.GroundSectionTop
import CharTwo.IndexedAlgebra

/-! # Linear criteria for the commutant of a height layer -/
namespace PhaseTwo.HeightCommutant
noncomputable section
open CharTwo CharTwo.Lattice CharTwo.AffineGroup CharTwo.AffineGroup.Flag.Data
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 650000

variable {K M α : Type} [Field K] [AddCommGroup M] [Module K M]

/-- A functional supported on one torus weight remains proportional after an
endomorphism if the kernel on this weight is stable. -/
theorem scalar_of_split (T : M →ₗ[K] M) (φ : M →ₗ[K] K)
    (E : α → M → Prop) (a : α)
    (split : ∀ x : M, ∃ (s : Finset α) (v : α → M),
      (∀ b, E b (v b)) ∧ (∀ b, E b (T (v b))) ∧ ∑ b ∈ s, v b = x)
    (support : ∀ b x, E b x → φ x ≠ 0 → b = a)
    (ker : ∀ x, E a x → φ x = 0 → φ (T x) = 0) :
    ∃ c : K, ∀ x, φ (T x) = c * φ x := by
  classical
  have vanish (x : M) (h : φ x = 0) : φ (T x) = 0 := by
    obtain ⟨s,v,hv,hw,rfl⟩ := split x
    rw [map_sum,map_sum]
    apply Finset.sum_eq_zero
    intro b hb
    by_cases he : b = a
    · subst b
      apply ker _ (hv _)
      rw [map_sum,Finset.sum_eq_single_of_mem a hb] at h
      · exact h
      intro i _ hi
      exact Classical.byContradiction fun hn => hi (support i _ (hv _) hn)
    exact Classical.byContradiction fun hn => he (support b _ (hw _) hn)
  by_cases h : ∀ x, φ x = 0
  · exact ⟨0,fun x => by rw [h,zero_mul]⟩
  push Not at h
  obtain ⟨y,hy⟩ := h
  refine ⟨φ (T y) / φ y,fun x => ?_⟩
  have hs := vanish (φ y • x - φ x • y)
    (by rw [map_sub,map_smul,map_smul,smul_eq_mul,smul_eq_mul,mul_comm,sub_self])
  rw [map_sub,map_smul,map_smul,map_sub,map_smul,map_smul,smul_eq_mul,smul_eq_mul,
    sub_eq_zero] at hs
  rw [div_mul_eq_mul_div,eq_div_iff hy,mul_comm _ (φ y),hs,mul_comm]

variable {B ι : Type} [CommRing B] [Algebra K B] [AddCommMonoid ι]

/-- A linear endomorphism preserving every height preserves the sum of all
layers of heights different from any fixed height. -/
theorem other_layers (D : IndexedAlgebra K B ι) (h : ι → ℤ)
    (U : D.sums →ₗ[K] D.sums)
    (hu : ∀ (m : ℤ) x, (∀ j, h j ≠ m → x.val.coeff j = 0) →
      ∀ j, h j ≠ m → (U x).val.coeff j = 0)
    (i : ι) (x : D.sums) (hx : ∀ j, h j = h i → x.val.coeff j = 0) :
    (U x).val.coeff i = 0 := by
  let f := (D.space i).subtype.comp ((D.component i).comp U)
  change f x = 0
  rw [← D.total x,map_sum]
  apply Finset.sum_eq_zero
  intro j hj
  have hji : h i ≠ h j := fun he => (Finsupp.mem_support_iff.mp hj) (hx j he.symm)
  refine hu (h j) _ ?_ i hji
  intro k hk
  exact congrArg Subtype.val (D.component_other (i := k) (j := j)
    (fun he => hk (congrArg h he)) (D.component j x))

end
end PhaseTwo.HeightCommutant
