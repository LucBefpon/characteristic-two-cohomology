import PhaseTwo.HeightRational

/-! # A canonical geometric model for every algebra action -/
namespace PhaseTwo.HeightField
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.Geometric
open scoped TensorProduct
open Algebra.TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 600000

variable {K A R : Type} [Field K] [CommRing A] [Algebra K A] [CommRing R] [Algebra K R]
    {G : AffineGroup K A} (L : Type) [Field L] [Algebra K L] (X : G.AlgebraAction R)

def rho : L ⊗[K] R →ₐ[L] (L ⊗[K] R) ⊗[L] (L ⊗[K] A) :=
  Scalar.extend L ((Scalar.tensor K L R A).comp X.ρ)

theorem rho_one (x : R) :
    rho L X ((1 : L) ⊗ₜ[K] x) = Scalar.tensor K L R A (X.ρ x) := by
  rw [rho,Scalar.extend_one,AlgHom.comp_apply]

variable {T : Type} [CommRing T] [Algebra L T] [Algebra K T] [IsScalarTower K L T]

theorem restrict_value (p : L ⊗[K] R →ₐ[L] T) (g : (G.extendField L).Point T) :
    Scalar.restrict L (actValue (rho L X) p g) =
      X.point (Scalar.restrict L p) (G.restrictPoint L T g) := by
  apply AlgHom.ext
  intro x
  rw [Scalar.restrict_eval,actValue,AlgHom.comp_apply,rho_one,X.point_def]
  generalize X.ρ x = z
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add,hx,hy]
  | tmul r a =>
    rw [Scalar.tensor_tmul,productMap_apply_tmul,productMap_apply_tmul,
      Scalar.restrict_eval,restrictPoint_eval]

def action : (G.extendField L).AlgebraAction (L ⊗[K] R) where
  ρ := rho L X
  one := by
    intro B _ _ p
    let : Algebra K B := Algebra.compHom B (algebraMap K L)
    let : IsScalarTower K L B := IsScalarTower.of_algebraMap_eq fun _ => rfl
    apply (Scalar.along (K := K) L).symm.injective
    change Scalar.restrict L _ = Scalar.restrict L _
    rw [restrict_value,map_one,X.point_one]
  mul := by
    intro B _ _ p g t
    let : Algebra K B := Algebra.compHom B (algebraMap K L)
    let : IsScalarTower K L B := IsScalarTower.of_algebraMap_eq fun _ => rfl
    apply (Scalar.along (K := K) L).symm.injective
    change Scalar.restrict L _ = Scalar.restrict L _
    rw [restrict_value,restrict_value,restrict_value,map_mul,X.point_mul]

theorem action_scalar (x : R) :
    (action L X).ρ (includeRight.toRingHom x) =
      (Scalar.Extends.original K L R).coactionMap A (X.ρ x) := by
  change rho L X ((1 : L) ⊗ₜ[K] x) = _
  rw [rho_one]
  generalize X.ρ x = z
  induction z using TensorProduct.inductionOn with
  | add a b ha hb => simp only [map_add,ha,hb]
  | tmul r a =>
    rw [Scalar.tensor_tmul,Scalar.Extends.coactionMap_tmul]
    rfl

end
end PhaseTwo.HeightField
