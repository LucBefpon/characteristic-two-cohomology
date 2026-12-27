import PhaseTwo.YonedaScalarExistence

/-! # Compatibility with the two distinguished trivial end modules -/

namespace PhaseTwo.YonedaScalar
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.Bar CharTwo.Bar.Resolution CharTwo.Bar.Yoneda
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 290000

variable {K L : Type} [Field K] [Field L] [Algebra K L]
    {A B : Type} [Ring A] [Ring B] [Algebra K A] [Algebra L B]
    {F : A →+* B} {X Y : Obj A} {X' Y' : Obj B} {n : ℕ}
attribute [local instance] scalars tower
variable {Z : Obj A} {Z' : Obj B}
    {i : X.V →ₛₗ[F] X'.V} {j : Y.V →ₛₗ[F] Y'.V}
    {k : Z.V →ₛₗ[F] Z'.V}

def groundLinear (d : X.V ≃+ K) (hd : ∀ c x, d (algebraMap K A c • x) = c * d x) :
    X.V ≃ₗ[K] K where
  __ := d
  map_smul' c x := hd c x

theorem extended_line (d : X.V ≃+ K) (d' : X'.V ≃+ L)
    (hd : ∀ c x, d (algebraMap K A c • x) = c * d x)
    (hd' : ∀ c x, d' (algebraMap L B c • x) = c * d' x)
    (hi : ∀ x, d' (i x) = algebraMap K L (d x)) : Extended K L F i := by
  let e := (LinearEquiv.baseChange K L _ _ (groundLinear d hd)).trans
    ((Algebra.TensorProduct.rid K L L).toLinearEquiv.trans (groundLinear d' hd').symm)
  refine ⟨e,fun x => ?_⟩
  apply (groundLinear d' hd').injective
  unfold e
  rw [LinearEquiv.trans_apply,LinearEquiv.trans_apply,LinearEquiv.apply_symm_apply]
  change Algebra.TensorProduct.rid K L L
      ((groundLinear d hd).toLinearMap.baseChange L ((1 : L) ⊗ₜ[K] x)) = d' (i x)
  rw [hi,LinearMap.baseChange_tmul,Algebra.TensorProduct.rid_tmul,Algebra.algebraMap_eq_smul_one]
  rfl

theorem ground_extended {ε : A →ₐ[K] K} {θ : B →ₐ[L] L}
    (a : (unitObj ε).V →ₛₗ[F] (unitObj θ).V)
    (ha : ∀ x, val θ (a x) = algebraMap K L (val ε x)) : Extended K L F a := by
  apply extended_line (i := a) (AddEquiv.refl K) (AddEquiv.refl L) _ _ ha
  · intro c x
    change ε (algebraMap K A c) * val ε x = c * val ε x
    rw [ε.commutes]; rfl
  · intro c x
    change θ (algebraMap L B c) * val θ x = c * val θ x
    rw [θ.commutes]; rfl

end
end PhaseTwo.YonedaScalar
