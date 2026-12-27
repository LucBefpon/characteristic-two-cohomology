import PhaseTwo.ManuscriptLineProduct

/-!
# Rank-one identities for an invertible module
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

variable [IsDomain R] (e : M ⊗[R] N ≃ₗ[R] R)

theorem nonzero : ∃ (x : M) (y : N), e (x ⊗ₜ[R] y) ≠ 0 := by
  by_contra! h
  have hall (t : M ⊗[R] N) : e t = 0 := by
    induction t with
    | tmul x y => exact h x y
    | add a b ha hb => rw [map_add,ha,hb,zero_add]
  exact one_ne_zero ((e.apply_symm_apply 1).symm.trans (hall _))

omit [IsDomain R] in
theorem faithful (x : M) (hx : ∀ y : N, e (x ⊗ₜ[R] y) = 0) : x = 0 := by
  have hz (y : N) : x ⊗ₜ[R] y = 0 := e.injective ((hx y).trans (map_zero e).symm)
  have hall (t : M ⊗[R] N) : e t • x = 0 := by
    induction t with
    | tmul z y =>
      let q := e.toLinearMap.comp (TensorProduct.mk R M N z)
      let g := (TensorProduct.rid R M).toLinearMap.comp (TensorProduct.map LinearMap.id q)
      exact (congrArg g (hz y)).trans (map_zero g)
    | add a b ha hb => rw [map_add,add_smul,ha,hb,zero_add]
  simpa only [LinearEquiv.apply_symm_apply,one_smul] using hall (e.symm 1)

theorem rank_one (x z : M) (y w : N) :
    e (x ⊗ₜ[R] w) * e (z ⊗ₜ[R] y) = e (z ⊗ₜ[R] w) * e (x ⊗ₜ[R] y) := by
  let f := e.toLinearMap.comp ((TensorProduct.mk R M N).flip w)
  let g := e.toLinearMap.comp (TensorProduct.mk R M N z)
  let h := TensorProduct.lift (f.smulRight g)
  let s := e (z ⊗ₜ[R] w)
  by_cases hs : s = 0
  · have ht : z ⊗ₜ[R] w = 0 := e.injective (hs.trans (map_zero e).symm)
    let φ := e.toLinearMap.comp ((TensorProduct.mk R M N).flip y)
    let ψ := e.toLinearMap.comp (TensorProduct.mk R M N x)
    let q := TensorProduct.lift (φ.smulRight ψ)
    rw [mul_comm (e (x ⊗ₜ[R] w)),show e (z ⊗ₜ[R] w) = 0 from hs,zero_mul]
    exact (congrArg q ht).trans (map_zero q)
  have he : s • (x ⊗ₜ[R] y) = e (x ⊗ₜ[R] y) • (z ⊗ₜ[R] w) := by
    apply e.injective
    rw [map_smul,map_smul,smul_eq_mul,smul_eq_mul,mul_comm]
  have hv := congrArg h he
  rw [map_smul,map_smul] at hv
  change s * (_ * _) = e (x ⊗ₜ[R] y) * (s*s) at hv
  apply mul_left_cancel₀ hs
  exact hv.trans (by unfold s;ring)

end
end PhaseTwo.ManuscriptPicard.Lines
