import PhaseTwo.GroundSectionTop

/-! # The multiplicative family of maximal weight lines -/
namespace PhaseTwo.GroundSection
noncomputable section
open CharTwo CharTwo.Lattice CharTwo.AffineGroup CharTwo.AffineGroup.Flag.Data
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 650000
variable {L A : Type} [Field L] [Infinite L] [CommRing A] [Algebra L A]
  {G : AffineGroup L A} {F : G.Flag} {d : F.Data}
open AddMonoidAlgebra

structure Top (d : F.Data) (i : d.Λ) (z : d.Cartan) : Prop where
  eigen : Eigen d i.val z
  only : ∀ j : d.Λ, j ≠ i → z.val.coeff j = 0

variable {i j : d.Λ} {z w : d.Cartan}

theorem top (p : d.SectionData) (hz : Eigen d i.val z)
    (hm : z ∈ d.cartanPiece d.height (d.height i.val)) : Top d i z := by
  refine ⟨hz,fun k hk => top_zero p hz hm k ?_⟩
  exact Classical.byContradiction fun h => hk (Subtype.ext (at_one hz k h).symm)

theorem Top.layer (hz : Top d i z) : z ∈ d.cartanPiece d.height (d.height i.val) :=
  fun k h => hz.only k (fun he => h (he ▸ rfl))

theorem Top.single_eq (hz : Top d i z) : z.val = single i (z.val.coeff i) := by
  classical
  apply AddMonoidAlgebra.ext
  apply Finsupp.ext
  intro k
  rw [coeff_single]
  by_cases h : k = i
  · rw [h,Finsupp.single_eq_same]
  rw [Finsupp.single_eq_of_ne h,hz.only k h]

theorem Top.smul (hz : Top d i z) (c : L) : Top d i (c • z) := by
  constructor
  · intro t ht k g
    rw [Subalgebra.coe_smul,coeff_smul,Finsupp.smul_apply,Pi.smul_apply,Pi.smul_apply,
      hz.eigen t ht,smul_eq_mul,smul_eq_mul,mul_left_comm]
  intro k h
  rw [Subalgebra.coe_smul,coeff_smul,Finsupp.smul_apply,hz.only k h,smul_zero]

theorem Top.sub (hz : Top d i z) (hw : Top d i w) : Top d i (z-w) := by
  constructor
  · intro t ht k g
    rw [Subalgebra.coe_sub,coeff_sub,Finsupp.sub_apply,Pi.sub_apply,Pi.sub_apply,
      hz.eigen t ht,hw.eigen t ht,mul_sub]
  intro k h
  rw [Subalgebra.coe_sub,coeff_sub,Finsupp.sub_apply,hz.only k h,hw.only k h,sub_zero]

theorem Top.unique (p : d.SectionData) (hz : Top d i z) (hw : Top d i w)
    (he : z.val.coeff i 1 = w.val.coeff i 1) : z = w := by
  apply sub_eq_zero.mp
  apply at_one_injective p (hz.sub hw).eigen (hz.sub hw).layer
  rw [Subalgebra.coe_sub,coeff_sub,Finsupp.sub_apply,Pi.sub_apply,he,sub_self]

theorem Top.one (d : F.Data) : Top d 0 1 := by
  classical
  constructor
  · rintro _ ⟨t,rfl⟩ k g
    change ((1 : AddMonoidAlgebra (G.Point L → L) d.Λ).coeff k) _ =
      F.T.χ 0 (F.T.τ t) * _
    rw [F.T.χ_apply,character_zero,Units.val_one,one_mul]
    change ((1 : AddMonoidAlgebra (G.Point L → L) d.Λ).coeff k) _ =
      ((1 : AddMonoidAlgebra (G.Point L → L) d.Λ).coeff k) _
    by_cases h : k = 0
    · rw [h,one_def,coeff_single,Finsupp.single_eq_same]; rfl
    rw [one_def,coeff_single,Finsupp.single_eq_of_ne h]; rfl
  intro k h
  rw [Subalgebra.coe_one,one_def,coeff_single,Finsupp.single_eq_of_ne h]

theorem Top.product (hz : Top d i z) (hw : Top d j w) :
    (z*w).val = single (i+j) (z.val.coeff i * w.val.coeff j) := by
  rw [Subalgebra.coe_mul,congrArg₂ (· * ·) hz.single_eq hw.single_eq,single_mul_single]

theorem Top.mul (hz : Top d i z) (hw : Top d j w) : Top d (i+j) (z*w) := by
  classical
  constructor
  · intro t ht k g
    rw [hz.product hw,coeff_single]
    by_cases h : k = i+j
    · rw [h,Finsupp.single_eq_same,Pi.mul_apply,Pi.mul_apply,hz.eigen t ht,hw.eigen t ht,
        mul_mul_mul_comm]
      obtain ⟨s,rfl⟩ := ht
      change F.T.χ _ _ * F.T.χ _ _ * _ = F.T.χ (i.val+j.val) _ * _
      rw [F.T.χ_apply,F.T.χ_apply,F.T.χ_apply,character_add,Units.val_mul]
    rw [Finsupp.single_eq_of_ne h,Pi.zero_apply,Pi.zero_apply,mul_zero]
  intro k h
  rw [hz.product hw,coeff_single,Finsupp.single_eq_of_ne h]

end
end PhaseTwo.GroundSection
