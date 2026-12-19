import CharTwo.Morphisms
import Mathlib.LinearAlgebra.Dual.Defs

/-!
# Convolution and the dual algebra of a finite affine group scheme

The construction works on the algebraic dual for any affine group scheme.
For a finite group scheme every functional is a distribution on the
finite scheme. In particular for `G.firstGroup` all distributions are
supported at the identity.
-/
namespace CharTwo.AffineGroup
open scoped TensorProduct
noncomputable section
set_option autoImplicit false

variable {K A B C : Type} [Field K] [CommRing A] [Algebra K A]
  [CommRing B] [Algebra K B] [CommRing C] [Algebra K C]
  (G : AffineGroup K A)

/-- The linear dual with convolution multiplication coming from `G.Δ`. -/
def Dual (_G : AffineGroup K A) := A →ₗ[K] K

namespace Dual
variable {G}

instance : AddCommGroup G.Dual := inferInstanceAs (AddCommGroup (A →ₗ[K] K))
instance : Module K G.Dual := inferInstanceAs (Module K (A →ₗ[K] K))

def lin (u : G.Dual) : A →ₗ[K] K := u

def ofLin (G : AffineGroup K A) (u : A →ₗ[K] K) : G.Dual := u

@[simp] theorem lin_ofLin (f : A →ₗ[K] K) : (ofLin G f).lin = f := rfl

def equiv (G : AffineGroup K A) : G.Dual ≃ₗ[K] (A →ₗ[K] K) :=
  LinearEquiv.refl K (A →ₗ[K] K)

@[ext] theorem ext {u v : G.Dual} (h : ∀ a, u.lin a = v.lin a) : u = v :=
  LinearMap.ext h

instance : One G.Dual := ⟨ofLin G G.ε.toLinearMap⟩
instance : Mul G.Dual := ⟨fun f g => ofLin G (G.conv f.lin g.lin)⟩

@[simp] theorem lin_one : (1 : G.Dual).lin = G.ε.toLinearMap := rfl
@[simp] theorem lin_zero : (0 : G.Dual).lin = 0 := rfl
@[simp] theorem lin_add (f g : G.Dual) : (f + g).lin = f.lin + g.lin := rfl
@[simp] theorem lin_sub (f g : G.Dual) : (f - g).lin = f.lin - g.lin := rfl
@[simp] theorem lin_smul (r : K) (f : G.Dual) : (r • f).lin = r • f.lin := rfl
theorem lin_mul (f g : G.Dual) : (f * g).lin = G.conv f.lin g.lin := rfl
theorem mul_apply (f g : G.Dual) (a : A) : (f * g).lin a = pair f.lin g.lin (G.Δ a) := rfl

instance : Ring G.Dual where
  __ := (inferInstance : AddCommGroup G.Dual)
  mul_assoc f g h := G.conv_assoc f.lin g.lin h.lin
  one_mul f := G.conv_one_mul f.lin
  mul_one f := G.conv_mul_one f.lin
  zero_mul f := by
    apply ext
    intro a
    rw [mul_apply, lin_zero]
    generalize G.Δ a = t
    induction t using TensorProduct.inductionOn with
    | tmul => simp
    | add t u ht hu => rw [map_add, ht, hu]; simp
  mul_zero f := by
    apply ext
    intro a
    rw [mul_apply, lin_zero]
    generalize G.Δ a = t
    induction t using TensorProduct.inductionOn with
    | tmul => simp
    | add t u ht hu => rw [map_add, ht, hu]; simp
  left_distrib f g h := by
    apply ext
    intro a
    simp only [mul_apply, lin_add, LinearMap.add_apply]
    generalize G.Δ a = t
    induction t using TensorProduct.inductionOn with
    | tmul => simp [mul_add]
    | add t u ht hu => simp only [map_add, ht, hu, add_add_add_comm]
  right_distrib f g h := by
    apply ext
    intro a
    simp only [mul_apply, lin_add, LinearMap.add_apply]
    generalize G.Δ a = t
    induction t using TensorProduct.inductionOn with
    | tmul => simp [add_mul]
    | add t u ht hu => simp only [map_add, ht, hu, add_add_add_comm]

instance : Algebra K G.Dual := Algebra.ofModule
  (by
    intro r f g
    apply ext
    intro a
    simp only [mul_apply, lin_smul, LinearMap.smul_apply]
    generalize G.Δ a = t
    induction t using TensorProduct.inductionOn with
    | tmul => simp [mul_assoc]
    | add t u ht hu => rw [map_add, ht, hu, map_add, smul_add])
  (by
    intro r f g
    apply ext
    intro a
    simp only [mul_apply, lin_smul, LinearMap.smul_apply]
    generalize G.Δ a = t
    induction t using TensorProduct.inductionOn with
    | tmul => simp [mul_left_comm]
    | add t u ht hu => rw [map_add, ht, hu, map_add, smul_add])

theorem algebraMap_lin (a : K) (x : A) :
    (algebraMap K G.Dual a).lin x = a * G.ε x := rfl

/-- Evaluation on the constant function one. -/
def augmentation (G : AffineGroup K A) : G.Dual →ₐ[K] K where
  toFun f := f.lin 1
  map_one' := map_one G.ε
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' f g := by
    rw [mul_apply, map_one]
    exact pair_tmul f.lin g.lin 1 1
  commutes' a := by rw [algebraMap_lin, map_one, mul_one]; rfl

@[simp] theorem augmentation_apply (f : G.Dual) : augmentation G f = f.lin 1 := rfl

end Dual

namespace Hom
variable {G} {H : AffineGroup K B} {L : AffineGroup K C}

/-- Pushforward of functionals, preserving convolution and augmentation. -/
def dual (f : G.Hom H) : G.Dual →ₐ[K] H.Dual where
  toFun u := Dual.ofLin H (u.lin.comp f.pull.toLinearMap)
  map_one' := Dual.ext f.counit
  map_mul' u v := by
    apply Dual.ext
    intro b
    change (u * v).lin (f.pull b) =
      pair (u.lin.comp f.pull.toLinearMap) (v.lin.comp f.pull.toLinearMap) (H.Δ b)
    rw [Dual.mul_apply, f.comul, pair_map]
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' r := Dual.ext fun b => congrArg (r * ·) (f.counit b)

@[simp] theorem dual_lin (f : G.Hom H) (u : G.Dual) (b : B) :
    (f.dual u).lin b = u.lin (f.pull b) := rfl

@[simp] theorem dual_aug (f : G.Hom H) (u : G.Dual) :
    Dual.augmentation H (f.dual u) = Dual.augmentation G u := by
  rw [Dual.augmentation_apply, dual_lin, map_one, Dual.augmentation_apply]

@[simp] theorem dual_id : (id G).dual = AlgHom.id K G.Dual := rfl
theorem dual_comp (g : H.Hom L) (f : G.Hom H) : (g.comp f).dual = g.dual.comp f.dual := rfl

end Hom
end
end CharTwo.AffineGroup
