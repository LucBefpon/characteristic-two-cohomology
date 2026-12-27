import PhaseTwo.ABFamilyTensor

/-! # Scalar extension of an action, retaining the parameter ring -/

namespace PhaseTwo.ABFamily
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.Canonical
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 850000
open CharTwo.Extension.ConstantRees CharTwo.Extension.TangentAndRees

variable {K A R T : Type} [Field K] [CommRing A] [Algebra K A]
    [CommRing R] [Algebra K R] [CommRing T] [Algebra K T]
    {G : AffineGroup K A} (S : Type) [CommRing S] [Algebra K S]

open Algebra.TensorProduct

/-- Keep G over K and let it act on the second factor of S ⊗ R. -/
def coaction (X : G.AlgebraAction R) : S ⊗[K] R →ₐ[K] (S ⊗[K] R) ⊗[K] A :=
  (Algebra.TensorProduct.assoc K K K S R A).symm.toAlgHom.comp
    (Algebra.TensorProduct.map (AlgHom.id K S) X.ρ)

theorem operator_tmul (X : G.AlgebraAction R) (u : G.Dual) (s : S) (x : R) :
    AlgebraAction.operator G (coaction S X) u (s ⊗ₜ[K] x) = s ⊗ₜ[K] X.rep.action u x := by
  change Bar.FiniteGroup.slice u.lin (coaction S X (s ⊗ₜ[K] x)) =
    s ⊗ₜ[K] Bar.FiniteGroup.slice u.lin (X.ρ x)
  rw [coaction, AlgHom.comp_apply, Algebra.TensorProduct.map_tmul, AlgHom.id_apply,
    AlgEquiv.coe_toAlgHom]
  generalize X.ρ x = t
  induction t using TensorProduct.inductionOn with
  | add x y hx hy => rw [TensorProduct.tmul_add, map_add, map_add, hx, hy, map_add,
      TensorProduct.tmul_add]
  | tmul r a =>
    rw [Algebra.TensorProduct.assoc_symm_tmul, Bar.FiniteGroup.slice_simple,
      Bar.FiniteGroup.slice_simple, TensorProduct.tmul_smul]

def action (X : G.AlgebraAction R) : G.AlgebraAction (S ⊗[K] R) := by
  refine AlgebraAction.ofOperator G (coaction S X) ?_ ?_
  · intro x
    induction x using TensorProduct.inductionOn with
    | add x y hx hy => rw [map_add, hx, hy]
    | tmul s r => rw [operator_tmul, map_one]; rfl
  · intro u v x
    induction x using TensorProduct.inductionOn with
    | add x y hx hy => rw [map_add, hx, hy, map_add, map_add]
    | tmul s r => rw [operator_tmul, operator_tmul, operator_tmul, map_mul]; rfl

theorem action_tmul (X : G.AlgebraAction R) (u : G.Dual) (s : S) (x : R) :
    (action S X).rep.action u (s ⊗ₜ[K] x) = s ⊗ₜ[K] X.rep.action u x :=
  operator_tmul S X u s x

theorem action_slice (X : G.AlgebraAction R) (u : G.Dual) (ℓ : S →ₗ[K] K) (x : S ⊗[K] R) :
    slice ℓ ((action S X).rep.action u x) = X.rep.action u (slice ℓ x) := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]
  | tmul s r => rw [action_tmul, slice_tmul, slice_tmul, map_smul]

/-- Extension of equivariance, as an identity on every test algebra. -/
theorem equivariant {X : G.AlgebraAction R} {Y : G.AlgebraAction T} {f : R →ₐ[K] T}
    (hf : X.Equivariant Y f) :
    (action S X).Equivariant (action S Y)
      ((Algebra.TensorProduct.map (AlgHom.id S S) f).restrictScalars K) := by
  apply AlgebraAction.equivariant_action.mpr
  intro u x
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]
  | tmul s r =>
    rw [AlgHom.restrictScalars_apply, Algebra.TensorProduct.map_tmul, action_tmul, action_tmul,
      AlgHom.restrictScalars_apply, Algebra.TensorProduct.map_tmul, hf.on_rep]

end
end PhaseTwo.ABFamily
