import PhaseTwo.ManuscriptLinePrincipal
import PhaseTwo.ManuscriptLineFactor

/-!
# Fractional representatives of tensor-invertible modules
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

variable [IsDomain R]

theorem represents (e : M ⊗[R] N ≃ₗ[R] R) :
    ∃ I : FractionUnits R, Nonempty (M ≃ₗ[R] I.val) := by
  obtain ⟨z,w,hs⟩ := nonzero e
  let F := FractionRing R
  let a := Algebra.linearMap R F
  have hi : Function.Injective a := IsFractionRing.injective R F
  let s := a (e (z ⊗ₜ[R] w))
  have hs' : s ≠ 0 := fun h => hs (hi (h.trans (map_zero _).symm))
  let f : M →ₗ[R] F := a.comp (e.toLinearMap.comp ((TensorProduct.mk R M N).flip w))
  let g : N →ₗ[R] F := s⁻¹ • a.comp (e.toLinearMap.comp (TensorProduct.mk R M N z))
  have hp (x : M) (y : N) : f x * g y = a (e (x ⊗ₜ[R] y)) := by
    change a (e (x ⊗ₜ[R] w)) * (s⁻¹ * a (e (z ⊗ₜ[R] y))) = _
    rw [mul_left_comm]
    change s⁻¹ * (algebraMap R F _ * algebraMap R F _) = _
    rw [← map_mul]
    refine (congrArg (fun t => s⁻¹ * algebraMap R F t) (rank_one e x z y w)).trans ?_
    rw [map_mul]
    exact inv_mul_cancel_left₀ hs' _
  have hf : Function.Injective f := by
    apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    apply faithful e x
    intro y
    apply hi
    rw [← hp,hx,zero_mul,map_zero]
  let I := LinearMap.range f
  let J := LinearMap.range g
  have he : I*J = 1 := by
    apply le_antisymm
    · apply Submodule.mul_le.mpr
      rintro _ ⟨x,rfl⟩ _ ⟨y,rfl⟩
      exact Submodule.mem_one.mpr ⟨_,(hp x y).symm⟩
    have hm (t : M ⊗[R] N) : a (e t) ∈ I*J := by
      induction t with
      | tmul x y => rw [← hp];exact Submodule.mul_mem_mul ⟨x,rfl⟩ ⟨y,rfl⟩
      | add b c hb hc => rw [map_add,map_add];exact Submodule.add_mem _ hb hc
    apply Submodule.one_le.mpr
    have h := hm (e.symm 1)
    rw [LinearEquiv.apply_symm_apply] at h
    exact (map_one (algebraMap R F)) ▸ h
  exact ⟨⟨I,J,he,(mul_comm _ _).trans he⟩,⟨LinearEquiv.ofInjective f hf⟩⟩

theorem line_iff : Line R M ↔ ∃ I : FractionUnits R, Nonempty (M ≃ₗ[R] I.val) := by
  constructor
  · rintro ⟨N,_,_,⟨e⟩⟩
    exact represents e
  rintro ⟨I,⟨e⟩⟩
  obtain ⟨N,_,_,⟨f⟩⟩ := invertible I
  exact ⟨N,inferInstance,inferInstance,⟨(TensorProduct.congr e (LinearEquiv.refl _ _)).trans f⟩⟩

end
end PhaseTwo.ManuscriptPicard.Lines
