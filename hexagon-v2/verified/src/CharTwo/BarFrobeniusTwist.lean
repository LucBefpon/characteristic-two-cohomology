import CharTwo.ScalarGroup
import CharTwo.ActionMaps

/-!
# Relative Frobenius as a homomorphism to the scalar twist

The two occurrences of the field in the base change have separate
roles. The extension map squares scalars while the resulting algebra
on the left tensor factor has its ordinary scalar action.
-/
namespace CharTwo
open scoped TensorProduct
noncomputable section
set_option autoImplicit false

namespace Relative

def Scalars (K : Type) := K
instance {K : Type} [Field K] : Field (Scalars K) := inferInstanceAs (Field K)
instance {K : Type} [Field K] [CharP K 2] : Algebra K (Scalars K) :=
  (frobenius K 2).toAlgebra

variable (K A : Type) [Field K] [CharP K 2] [CommRing A] [Algebra K A]

/-- The scalar extension of A along the absolute Frobenius of the field. -/
def Twist := Scalars K ⊗[K] A

instance : CommRing (Twist K A) := inferInstanceAs (CommRing (Scalars K ⊗[K] A))
instance : Algebra K (Twist K A) :=
  inferInstanceAs (Algebra (Scalars K) (Scalars K ⊗[K] A))

def Target (_K A : Type) := A

instance : CommRing (Target K A) := inferInstanceAs (CommRing A)
instance : Algebra K (Target K A) := ((algebraMap K A).comp (frobenius K 2)).toAlgebra
instance : Algebra (Scalars K) (Target K A) := inferInstanceAs (Algebra K A)
instance : IsScalarTower K (Scalars K) (Target K A) := IsScalarTower.of_algebraMap_eq fun _ => rfl

def square : A →ₐ[K] Target K A where
  toFun a := a^2
  map_one' := one_pow _
  map_zero' := zero_pow (by decide)
  map_add' := AffineGroup.add_sq K
  map_mul' a b := mul_pow a b _
  commutes' c := (map_pow (algebraMap K A) c 2).symm

/-- The comorphism of relative Frobenius, sending c ⊗ a to c a². -/
def pull : Twist K A →ₐ[K] A := by
  let f := Scalar.extend (Scalars K) (square K A)
  exact f

def gen (a : A) : Twist K A := (1 : Scalars K) ⊗ₜ[K] a

theorem pull_gen (a : A) : pull K A (gen K A a) = a ^ 2 :=
  Scalar.extend_one (Scalars K) (square K A) a

theorem gen_smul (c : K) (a : A) : gen K A (c • a) = c^2 • gen K A a := by
  change (1 : Scalars K) ⊗ₜ[K] (c • a) = _
  rw [← TensorProduct.smul_tmul,Algebra.smul_def,mul_one]
  exact (Scalar.smul_one (K := K) (Scalars K) (algebraMap K (Scalars K) c) a).symm

theorem induction {P : Twist K A → Prop} (x : Twist K A) (hg : ∀ a, P (gen K A a))
    (ha : ∀ y z, P y → P z → P (y+z)) (hs : ∀ (c : K) y, P y → P (c • y)) : P x := by
  change Scalars K ⊗[K] A at x
  induction x using TensorProduct.inductionOn with
  | add s t h₁ h₂ => exact ha s t h₁ h₂
  | tmul c a =>
    rw [← Scalar.smul_one]
    exact hs c (gen K A a) (hg a)

theorem gen_square (x : Twist K A) : gen K A (pull K A x) = x^2 := by
  induction x using induction K A with
  | hg a =>
    rw [pull_gen]
    have h := Algebra.TensorProduct.tmul_pow (R := K) (1 : Scalars K) a 2
    rw [one_pow] at h
    exact h.symm
  | ha s t hs ht =>
    rw [map_add,show ∀ a b, gen K A (a+b) = gen K A a + gen K A b from
      fun a b => TensorProduct.tmul_add _ a b,hs,ht,AffineGroup.add_sq K]
  | hs c x hx => rw [map_smul,gen_smul,hx,smul_pow]

theorem ext {R : Type} [CommRing R] [Algebra K R] {f g : Twist K A →ₐ[K] R}
    (h : ∀ a, f (gen K A a) = g (gen K A a)) : f = g := by
  apply AlgHom.ext
  intro x
  induction x using induction K A with
  | hg a => exact h a
  | ha s t hs ht => rw [map_add,map_add,hs,ht]
  | hs c x hx => rw [map_smul,map_smul,hx]

end Relative

namespace AffineGroup
variable {K A : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A] (G : AffineGroup K A)

def frobeniusTwist : AffineGroup K (Relative.Twist K A) := G.extendField (Relative.Scalars K)

end AffineGroup
end
end CharTwo
