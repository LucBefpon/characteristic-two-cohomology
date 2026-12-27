import PhaseTwo.HeightKernelScalar

/-! # Extension and reflection of height stages in a kernel -/

namespace PhaseTwo.HeightKernel
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag.Data
open _root_.PhaseTwo.HeightField
set_option autoImplicit false
set_option maxHeartbeats 720000
variable {K A B C D : Type} [Field K] [CommRing A] [Algebra K A]
    [CommRing B] [Algebra K B] [CommRing C] [Algebra K C] [CommRing D] [Algebra K D]
    {L : AffineGroup K A} {G : AffineGroup K B}
    {X : G.AlgebraAction C} {Y : L.AlgebraAction D} {ι : L.Hom G}
    {F : L.Flag} {d : F.Data}
open scoped TensorProduct
variable {E R S : Type} [Field E] [Algebra K E]
    [CommRing R] [Algebra E R] [CommRing S] [Algebra E S]
    {j : C →+* R} {k : D →+* S} {p : C →ₐ[K] D} {q : R →ₐ[E] S}
    (h : Scalar.Extends K E j) (t : Scalar.Extends K E k) (hp : ∀ x, q (j x) = k (p x))
variable [CharP K 2] [CharP E 2] [Algebra.FiniteType K A]
    {U : L.AlgebraAction C} {W : (L.extendField E).AlgebraAction R}
    {Z : (L.extendField E).AlgebraAction S}
    (he : ∀ x, W.ρ (j x) = h.coactionMap A (U.ρ x))
    (ht : ∀ x, Z.ρ (k x) = t.coactionMap A (Y.ρ x))


include t hp he

theorem stage_scalar (red : L.Reductive) (m : ℤ) :
    extendSpace h (stage red U p m) = stage (red.extendField E) W q m := by
  rw [stage,stage,extend_inter,extend_kernel h t hp,half_space,half_space,height_scalar h he red]

theorem stage_part (red : L.Reductive) (m : ℤ) (x : R) :
    x ∈ stage (red.extendField E) W q m ↔ ∀ b : E →ₗ[K] K, h.part b x ∈ stage red U p m := by
  rw [← stage_scalar h t hp he red,mem_extendSpace]

theorem stage_original (red : L.Reductive) (m : ℤ) (x : C) :
    j x ∈ stage (red.extendField E) W q m ↔ x ∈ stage red U p m := by
  rw [← stage_scalar h t hp he red,mem_ground_extend]

def stageEquiv (red : L.Reductive) (m : ℤ) :
    E ⊗[K] (stage red U p m) ≃ₗ[E] stage (red.extendField E) W q m :=
  restrictSpace h _ _ (stage_scalar h t hp he red m)

theorem stageEquiv_tmul (red : L.Reductive) (m : ℤ) (c : E) (x : stage red U p m) :
    (stageEquiv h t hp he red m (c ⊗ₜ[K] x)).val = c • j x.val :=
  restrictSpace_tmul _ _ _ _ _ _

include ht in
theorem strict_iff (red : L.Reductive) (m : ℤ) :
    ((half (height red U)).space m).map p.toLinearMap = (half (height red Y)).space m ↔
    ((half (height (red.extendField E) W)).space m).map q.toLinearMap =
      (half (height (red.extendField E) Z)).space m := by
  rw [← (extend_injective t).eq_iff,extend_image h t hp,
    half_space,half_space,half_space,half_space,height_scalar h he red,height_scalar t ht red]


end
end PhaseTwo.HeightKernel
