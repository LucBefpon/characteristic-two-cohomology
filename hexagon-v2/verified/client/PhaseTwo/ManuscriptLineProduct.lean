import PhaseTwo.ManuscriptPicardPairDual

/-!
# Tensor product represents multiplication of invertible fractional ideals
-/
namespace PhaseTwo.ManuscriptPicard.Lines
noncomputable section
open Grading
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 680000
set_option synthInstance.maxHeartbeats 100000

variable {R M N P L : Type} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N]
    [Module R N] [AddCommGroup P] [Module R P] [Field L] [Algebra R L] [IsFractionRing R L]
    {I J U : Submodule R L}

/-- A tensor-invertible module, as used for line bundles on an affine scheme. -/
def Line (R M : Type) [CommRing R] [AddCommGroup M] [Module R M] : Prop :=
  ∃ (N : Type) (_ : AddCommGroup N) (_ : Module R N), Nonempty ((M ⊗[R] N) ≃ₗ[R] R)

def multiply (I J : Submodule R L) : I ⊗[R] J →ₗ[R] L :=
  (LinearMap.mul' R L).comp (TensorProduct.map I.subtype J.subtype)

omit [IsFractionRing R L] in
theorem mul_range (I J : Submodule R L) : LinearMap.range (multiply I J) = I*J := by
  apply le_antisymm
  · rintro _ ⟨t,rfl⟩
    induction t with
    | tmul x y => exact Submodule.mul_mem_mul x.property y.property
    | add a b ha hb => rw [map_add];exact Submodule.add_mem _ ha hb
  exact Submodule.mul_le.mpr fun x hx y hy => ⟨⟨x,hx⟩ ⊗ₜ[R] ⟨y,hy⟩,rfl⟩

theorem kills (h : J*U = 1) (a : M) (h₀ : ∀ x y, pair h x y • a = 0) : a = 0 := by
  have hr : ∀ z ∈ J*U, ∃ b : R, algebraMap R L b = z ∧ b • a = 0 := by
    intro z hz
    refine Submodule.mul_induction_on hz ?_ ?_
    · intro x hx y hy
      exact ⟨_,pair_map h ⟨x,hx⟩ ⟨y,hy⟩,h₀ _ _⟩
    intro x y hx hy
    obtain ⟨b,rfl,hb⟩ := hx
    obtain ⟨c,rfl,hc⟩ := hy
    exact ⟨b+c,map_add _ _ _,by rw [add_smul,hb,hc,zero_add]⟩
  obtain ⟨b,hb,h₀⟩ := hr 1 (by rw [h]; exact Submodule.one_le.mp le_rfl)
  rwa [show b = 1 from IsFractionRing.injective R L (hb.trans (map_one _).symm),one_smul] at h₀

def contract (h : J*U = 1) (y : U) (I : Submodule R L) : I ⊗[R] J →ₗ[R] I :=
  (TensorProduct.rid R I).toLinearMap.comp
    (TensorProduct.map LinearMap.id ((pairing h).flip y))

theorem contract_val (h : J*U = 1) (y : U) (t : I ⊗[R] J) :
    (contract h y I t).val = multiply I J t * y.val := by
  induction t with
  | add a b ha hb => rw [map_add,Submodule.coe_add,ha,hb,map_add,add_mul]
  | tmul a b =>
    change (pair h b y • a : I).val = a.val * b.val * y.val
    rw [Submodule.coe_smul_of_tower,Algebra.smul_def,pair_map,mul_comm _ a.val,mul_assoc]

theorem contract_recover (h : J*U = 1) (x : J) (y : U) (t : I ⊗[R] J) :
    contract h y I t ⊗ₜ[R] x = pair h x y • t := by
  induction t with
  | add a b ha hb => rw [map_add,TensorProduct.add_tmul,ha,hb,smul_add]
  | tmul a b =>
    change (pair h b y • a) ⊗ₜ[R] x = _
    have he : pair h b y • x = pair h x y • b := by
      apply Subtype.ext
      simp only [Submodule.coe_smul_of_tower,Algebra.smul_def,pair_map]
      ring
    rw [TensorProduct.smul_tmul,he,TensorProduct.tmul_smul]

theorem mul_injective (I : Submodule R L) (h : J*U = 1) :
    Function.Injective (multiply I J) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro t ht
  apply kills h
  intro x y
  have he : contract h y I t = 0 := Subtype.ext (by rw [contract_val,ht,zero_mul];rfl)
  rw [← contract_recover,he,TensorProduct.zero_tmul]

def product (I : Submodule R L) (h : J*U = 1) : I ⊗[R] J ≃ₗ[R] ↥(I*J) :=
  (LinearEquiv.ofInjective (multiply I J) (mul_injective I h)).trans
    (LinearEquiv.ofEq _ _ (mul_range I J))

end
end PhaseTwo.ManuscriptPicard.Lines
