import PhaseTwo.CoverTwistTransport
import CharTwo.ScalarGroup

/-! # The semilinear action on an extended affine group -/

namespace PhaseTwo.CoverTwist
noncomputable section
open CharTwo CharTwo.AffineGroup
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 700000

variable {K L : Type} [Field K] [Field L] [Algebra K L]
    {A R S : Type} [CommRing A] [Algebra K A]
    [CommRing R] [Algebra L R] [CommRing S] [Algebra L S]
    {σ : L ≃ₐ[K] L} {v : R ≃+* S}


/-- Semilinearity over L implies linearity over K. -/
def Semi.forget [Algebra K R] [Algebra K S] [IsScalarTower K L R] [IsScalarTower K L S]
    (h : Semi σ v) : R ≃ₐ[K] S :=
  AlgEquiv.ofRingEquiv (f := v) fun c => by
    rw [IsScalarTower.algebraMap_apply K L R,h,σ.commutes,← IsScalarTower.algebraMap_apply K L S]

def coefficients (σ : L ≃ₐ[K] L) (A : Type) [CommRing A] [Algebra K A] :
    (L ⊗[K] A) ≃+* (L ⊗[K] A) :=
  (Algebra.TensorProduct.congr σ (AlgEquiv.refl : A ≃ₐ[K] A)).toRingEquiv

theorem coefficients_apply (σ : L ≃ₐ[K] L) (c : L) (a : A) :
    coefficients σ A (c ⊗ₜ[K] a) = σ c ⊗ₜ[K] a := rfl

theorem coefficients_base (σ : L ≃ₐ[K] L) (a : A) :
    coefficients σ A (1 ⊗ₜ[K] a) = 1 ⊗ₜ[K] a := by
  rw [coefficients_apply,map_one]

theorem coefficients_semi (σ : L ≃ₐ[K] L) (A : Type) [CommRing A] [Algebra K A] :
    Semi σ (coefficients σ A) := fun _ => rfl

theorem coefficients_points (H : AffineGroup K A)
    [Algebra K R] [Algebra K S] [IsScalarTower K L R] [IsScalarTower K L S]
    (h : Semi σ v) (x : (H.extendField L).Point R) :
    H.restrictPoint L S ⟨(coefficients_semi σ A).map h x.eval⟩ =
      Point.extend h.forget.toAlgHom (H.restrictPoint L R x) := by
  apply Point.ext
  apply AlgHom.ext
  intro a
  change (coefficients_semi σ A).map h x.eval (1 ⊗ₜ[K] a) = v (x.eval (1 ⊗ₜ[K] a))
  conv_lhs => rw [← coefficients_base σ a]
  exact (coefficients_semi σ A).map_apply h x.eval _

def baseAction (H : AffineGroup K A) (σ : L ≃ₐ[K] L) :
    Transport σ (H.extendField L) (H.extendField L) where
  ring := coefficients σ A
  scalar := coefficients_semi σ A
  product := by
    intro R S _ _ _ _ v hv x y
    let := Algebra.compHom R (algebraMap K L)
    let := Algebra.compHom S (algebraMap K L)
    let : IsScalarTower K L R := IsScalarTower.of_algebraMap_eq fun _ => rfl
    let : IsScalarTower K L S := IsScalarTower.of_algebraMap_eq fun _ => rfl
    apply (H.restrictPoint L S).injective
    rw [map_mul,coefficients_points H hv,coefficients_points H hv,coefficients_points H hv,
      map_mul,map_mul]


end
end PhaseTwo.CoverTwist
