import CharTwo.Affine
import Mathlib.RingTheory.TensorProduct.Finite

/-!
# Extension of coordinates along a field extension

An algebra map out of the tensor product is determined by its
values on the original coordinates. For coproducts the target is a
tensor product over the larger field.
-/
namespace CharTwo.Scalar
open Algebra.TensorProduct
open scoped TensorProduct
noncomputable section
set_option autoImplicit false

variable {K A B C D R : Type} [Field K] [CommRing A] [Algebra K A]
  [CommRing B] [Algebra K B] (L : Type) [Field L] [Algebra K L]
  [CommRing R] [Algebra K R] [Algebra L R] [IsScalarTower K L R]

def extend (f : A →ₐ[K] R) : L ⊗[K] A →ₐ[L] R :=
  Algebra.TensorProduct.lift (Algebra.ofId L R) f (fun _ _ => Commute.all _ _)

theorem extend_tmul (f : A →ₐ[K] R) (c : L) (a : A) :
    extend L f (c ⊗ₜ[K] a) = algebraMap L R c * f a :=
  lift_tmul _ _ _ _ _

@[simp] theorem extend_one (f : A →ₐ[K] R) (a : A) :
    extend L f ((1 : L) ⊗ₜ[K] a) = f a := by rw [extend_tmul,map_one,one_mul]

def restrict (f : L ⊗[K] A →ₐ[L] R) : A →ₐ[K] R :=
  (f.restrictScalars K).comp includeRight

theorem restrict_eval (f : L ⊗[K] A →ₐ[L] R) (a : A) :
    restrict L f a = f ((1 : L) ⊗ₜ[K] a) := rfl

theorem smul_one (c : L) (a : A) :
    c • ((1 : L) ⊗ₜ[K] a) = c ⊗ₜ[K] a := by
  rw [TensorProduct.smul_tmul',smul_eq_mul,mul_one]

omit [Algebra K R] [IsScalarTower K L R] in
theorem map_tmul (f : L ⊗[K] A →ₐ[L] R) (c : L) (a : A) :
    f (c ⊗ₜ[K] a) = c • f ((1 : L) ⊗ₜ[K] a) := by
  rw [← smul_one,map_smul]

theorem ext {f g : L ⊗[K] A →ₐ[L] R}
    (h : ∀ a, f ((1 : L) ⊗ₜ[K] a) = g ((1 : L) ⊗ₜ[K] a)) : f = g :=
  Algebra.TensorProduct.ext' (fun c a => by rw [map_tmul,map_tmul L g,h])

def along : (A →ₐ[K] R) ≃ (L ⊗[K] A →ₐ[L] R) where
  toFun := extend L
  invFun := restrict L
  left_inv f := AlgHom.ext fun a => extend_one L f a
  right_inv f := ext L fun a => extend_one L (restrict L f) a

variable [CommRing C] [Algebra K C] [Algebra L C] [IsScalarTower K L C]
  [CommRing D] [Algebra K D] [Algebra L D] [IsScalarTower K L D]

def tmap (f : A →ₐ[K] C) (g : B →ₐ[K] D) : A ⊗[K] B →ₐ[K] C ⊗[L] D :=
  productMap (((includeLeft (R := L) (S := L) (B := D)).restrictScalars K).comp f)
    (((includeRight (R := L) (A := C)).restrictScalars K).comp g)

theorem tmap_tmul (f : A →ₐ[K] C) (g : B →ₐ[K] D) (a : A) (b : B) :
    tmap L f g (a ⊗ₜ[K] b) = f a ⊗ₜ[L] g b := by
  rw [tmap,productMap_apply_tmul]
  change (f a ⊗ₜ[L] (1 : D)) * ((1 : C) ⊗ₜ[L] g b) = _
  rw [tmul_mul_tmul,one_mul,mul_one]

def tensor (K L A B : Type) [Field K] [Field L] [Algebra K L] [CommRing A] [Algebra K A]
    [CommRing B] [Algebra K B] :
    A ⊗[K] B →ₐ[K] (L ⊗[K] A) ⊗[L] (L ⊗[K] B) :=
  tmap L includeRight includeRight

theorem tensor_tmul (a : A) (b : B) :
    tensor K L A B (a ⊗ₜ[K] b) = ((1 : L) ⊗ₜ[K] a) ⊗ₜ[L] ((1 : L) ⊗ₜ[K] b) :=
  tmap_tmul L _ _ _ _

theorem tensor_product (f : L ⊗[K] A →ₐ[L] R) (g : L ⊗[K] B →ₐ[L] R) (x : A ⊗[K] B) :
    productMap f g (tensor K L A B x) = productMap (restrict L f) (restrict L g) x := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add,map_add,map_add,hx,hy]
  | tmul a b => rw [tensor_tmul,productMap_apply_tmul,productMap_apply_tmul];rfl

end
end CharTwo.Scalar
