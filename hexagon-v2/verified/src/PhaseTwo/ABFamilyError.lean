import PhaseTwo.ABFamilyAction

/-! # The exact quadratic error of a family of algebra morphisms -/

namespace PhaseTwo.ABFamily
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.Canonical
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 850000
open CharTwo.Extension.ConstantRees CharTwo.Extension.TangentAndRees

variable {K A R T : Type} [Field K] [CommRing A] [Algebra K A]
    [CommRing R] [Algebra K R] [CommRing T] [Algebra K T]
    {G : AffineGroup K A} {S : Type} [CommRing S] [Algebra K S]
    (e : R ≃ₐ[K] T) (f : S ⊗[K] R →ₐ[S] S ⊗[K] T)
open Algebra.TensorProduct

def delta : R →ₗ[K] S ⊗[K] T :=
  ((f.restrictScalars K).comp includeRight).toLinearMap -
    (includeRight.comp e.toAlgHom).toLinearMap

theorem delta_apply (x : R) : delta e f x = f (1 ⊗ₜ[K] x) - 1 ⊗ₜ[K] e x := rfl

def coeff (u : S →ₗ[K] K) : R →ₗ[K] R :=
  e.symm.toLinearMap.comp ((slice u).comp (delta e f))

theorem coeff_apply (u : S →ₗ[K] K) (x : R) : e (coeff e f u x) = slice u (delta e f x) :=
  e.apply_symm_apply _

theorem delta_mul (x y : R) :
    delta e f (x*y) = delta e f x * delta e f y +
      (delta e f x * (1 ⊗ₜ[K] e y) + delta e f y * (1 ⊗ₜ[K] e x)) := by
  have h (x y : R) : ((1 : S) ⊗ₜ[K] (x*y)) = (1 ⊗ₜ[K] x) * (1 ⊗ₜ[K] y) := by
    rw [tmul_mul_tmul, one_mul]
  have h' (x y : T) : ((1 : S) ⊗ₜ[K] (x*y)) = (1 ⊗ₜ[K] x) * (1 ⊗ₜ[K] y) := by
    rw [tmul_mul_tmul, one_mul]
  rw [delta_apply, delta_apply, delta_apply, h, map_mul, map_mul, h']
  ring

theorem error_formula (u : S →ₗ[K] K) (x y : R) :
    e (coeff e f u (x*y) - (coeff e f u x * y + x * coeff e f u y)) =
      slice u (delta e f x * delta e f y) := by
  rw [map_sub, map_add, map_mul e, map_mul e, coeff_apply, coeff_apply, coeff_apply,
    delta_mul, map_add, map_add, slice_mul, slice_mul, mul_comm (e x), add_sub_cancel_right]

theorem delta_action {X : G.AlgebraAction R} {Y : G.AlgebraAction T}
    (he : X.Equivariant Y e.toAlgHom)
    (hf : (action S X).Equivariant (action S Y) (f.restrictScalars K))
    (v : G.Dual) (x : R) :
    (action S Y).rep.action v (delta e f x) = delta e f (X.rep.action v x) := by
  have h := hf.on_rep v ((1 : S) ⊗ₜ[K] x)
  rw [action_tmul, AlgHom.restrictScalars_apply, AlgHom.restrictScalars_apply] at h
  rw [delta_apply, delta_apply, map_sub, h, action_tmul]
  exact congrArg (fun y => f (1 ⊗ₜ[K] X.rep.action v x) - (1 ⊗ₜ[K] y)) (he.on_rep v x)

theorem coeff_action {X : G.AlgebraAction R} {Y : G.AlgebraAction T}
    (he : X.Equivariant Y e.toAlgHom)
    (hf : (action S X).Equivariant (action S Y) (f.restrictScalars K))
    (u : S →ₗ[K] K) (v : G.Dual) (x : R) :
    X.rep.action v (coeff e f u x) = coeff e f u (X.rep.action v x) := by
  apply e.injective
  have h (z : R) : Y.rep.action v (e z) = e (X.rep.action v z) := he.on_rep v z
  rw [← h, coeff_apply, coeff_apply, ← action_slice, delta_action e f he hf]

end
end PhaseTwo.ABFamily
