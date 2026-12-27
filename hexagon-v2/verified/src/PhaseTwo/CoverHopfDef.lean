import PhaseTwo.CoverTwistDef
import CharTwo.ScalarExtension
import CharTwo.BarScalarNatural

/-! # Hopf descent data under a field extension -/

namespace PhaseTwo.CoverHopf
noncomputable section
open CharTwo CharTwo.AffineGroup
open Algebra.TensorProduct
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 700000

variable {K L : Type} [Field K] [Field L] [Algebra K L]
    {A B R : Type} [CommRing A] [Algebra K A] [CommRing B] [Algebra L B]
    [Algebra K B] [IsScalarTower K L B] [CommRing R] [Algebra K R]
    {H : AffineGroup K A} {Y : AffineGroup L B}
    {π : Y.Hom (H.extendField L)} {i : R →ₐ[K] B}


def tensor (i : R →ₐ[K] B) : R ⊗[K] R →ₐ[K] B ⊗[L] B :=
  productMap (((includeLeft : B →ₐ[L] B ⊗[L] B).restrictScalars K).comp i)
    (((includeRight : B →ₐ[L] B ⊗[L] B).restrictScalars K).comp i)

theorem tensor_tmul (i : R →ₐ[K] B) (x y : R) :
    tensor (L := L) i (x ⊗ₜ[K] y) = i x ⊗ₜ[L] i y := by
  rw [tensor,productMap_apply_tmul]
  change (i x ⊗ₜ[L] (1 : B)) * ((1 : B) ⊗ₜ[L] i y) = _
  rw [tmul_mul_tmul,one_mul,mul_one]

structure Data (π : Y.Hom (H.extendField L)) (i : R →ₐ[K] B) : Prop where
  extends_ : Scalar.Extends K L i.toRingHom
  base : ∀ a : A, π.pull (1 ⊗ₜ[K] a) ∈ i.range
  counit : ∀ r : R, Y.ε (i r) ∈ Set.range (algebraMap K L)
  inv : ∀ r : R, Y.σ (i r) ∈ i.range
  mul : ∀ r : R, Y.Δ (i r) ∈ (tensor (L := L) i).range


end
end PhaseTwo.CoverHopf
