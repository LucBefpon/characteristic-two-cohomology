import CharTwo.Conjugation

/-!
# Infinitesimal conjugation in the convolution algebra

For a parameter g, specialize g at the identity and apply a tangent
functional in the parameter slot. The latter satisfies a product rule
for convolution. This works equally for points and linear functionals
on the coordinate algebra.
-/
namespace CharTwo.AffineGroup
noncomputable section
open scoped TensorProduct
open Algebra.TensorProduct
set_option autoImplicit false
variable {K A B R : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
  [CommRing R] [Algebra K R] (G : AffineGroup K A)

theorem conv_add_left (u v w : A →ₗ[K] B) :
    G.conv (u + v) w = G.conv u w + G.conv v w := by
  ext a
  rw [LinearMap.add_apply, conv_apply, conv_apply, conv_apply]
  generalize G.Δ a = t
  induction t using TensorProduct.inductionOn with
  | add t s ht hs => simp only [map_add, ht, hs, add_add_add_comm]
  | tmul a b => rw [pair_tmul, pair_tmul, pair_tmul, LinearMap.add_apply, add_mul]

theorem conv_add_right (u v w : A →ₗ[K] B) :
    G.conv u (v + w) = G.conv u v + G.conv u w := by
  ext a
  rw [LinearMap.add_apply, conv_apply, conv_apply, conv_apply]
  generalize G.Δ a = t
  induction t using TensorProduct.inductionOn with
  | add t s ht hs => simp only [map_add, ht, hs, add_add_add_comm]
  | tmul a b => rw [pair_tmul, pair_tmul, pair_tmul, LinearMap.add_apply, mul_add]

@[simp] theorem conv_zero_left (w : A →ₗ[K] B) : G.conv 0 w = 0 := by
  have h := G.conv_add_left 0 0 w
  rw [zero_add] at h
  exact add_left_cancel (h.symm.trans (add_zero _).symm)

@[simp] theorem conv_zero_right (w : A →ₗ[K] B) : G.conv w 0 = 0 := by
  have h := G.conv_add_right w 0 0
  rw [zero_add] at h
  exact add_left_cancel (h.symm.trans (add_zero _).symm)

theorem conv_extend (f : B →ₐ[K] R) (u v : A →ₗ[K] B) :
    f.toLinearMap.comp (G.conv u v) =
      G.conv (f.toLinearMap.comp u) (f.toLinearMap.comp v) := by
  ext a
  rw [LinearMap.comp_apply, AlgHom.toLinearMap_apply, conv_apply, conv_apply]
  generalize G.Δ a = t
  induction t using TensorProduct.inductionOn with
  | add t s ht hs => simp only [map_add, ht, hs]
  | tmul a b => rw [pair_tmul, pair_tmul, map_mul]; rfl

theorem one_conv (v : A →ₗ[K] B) : G.conv (1 : G.Point B).eval.toLinearMap v = v :=
  G.conv_one_mul v

theorem conv_one (v : A →ₗ[K] B) : G.conv v (1 : G.Point B).eval.toLinearMap = v :=
  G.conv_mul_one v

/-- Specialization and derivative in the group parameter. -/
def atOne (B : Type) [CommRing B] [Algebra K B] : B ⊗[K] A →ₐ[K] B :=
  productMap (AlgHom.id K B) (1 : G.Point B).eval

def slope (v : G.lie) : B ⊗[K] A →ₗ[K] B := Bar.FiniteGroup.slice v.val.lin

theorem atOne_tmul (b : B) (a : A) : G.atOne B (b ⊗ₜ[K] a) = G.ε a • b := by
  rw [atOne, productMap_apply_tmul, Point.one_eval, Algebra.smul_def, mul_comm, AlgHom.id_apply]

theorem atOne_slice (t : B ⊗[K] A) :
    G.atOne B t = Bar.FiniteGroup.slice G.ε.toLinearMap t := by
  induction t using TensorProduct.inductionOn with
  | add t s ht hs => rw [map_add, ht, hs, map_add]
  | tmul a b => rw [atOne_tmul, Bar.FiniteGroup.slice_simple]; rfl

variable {G}

theorem slope_mul (v : G.lie) (t s : B ⊗[K] A) :
    G.slope v (t*s) = G.atOne B t * G.slope v s + G.atOne B s * G.slope v t := by
  rw [G.atOne_slice, G.atOne_slice]
  exact AlgebraAction.slice_product v t s

theorem slope_conv (v : G.lie) (f g : A →ₗ[K] B ⊗[K] A) :
    (G.slope v).comp (G.conv f g) =
      G.conv ((G.atOne B).toLinearMap.comp f) ((G.slope v).comp g) +
      G.conv ((G.slope v).comp f) ((G.atOne B).toLinearMap.comp g) := by
  ext a
  rw [LinearMap.comp_apply, LinearMap.add_apply, conv_apply, conv_apply, conv_apply]
  generalize G.Δ a = t
  induction t using TensorProduct.inductionOn with
  | add t s ht hs => simp only [map_add, ht, hs, add_add_add_comm]
  | tmul a b =>
    rw [pair_tmul, pair_tmul, pair_tmul, slope_mul, mul_comm (G.atOne B (g b))]
    rfl

theorem slope_point (v : G.lie) (x y : G.Point (B ⊗[K] A)) :
    (G.slope v).comp (x*y).eval.toLinearMap =
      G.conv (Point.extend (G.atOne B) x).eval.toLinearMap ((G.slope v).comp y.eval.toLinearMap) +
      G.conv ((G.slope v).comp x.eval.toLinearMap) (Point.extend (G.atOne B) y).eval.toLinearMap := by
  rw [Point.mul_lin, slope_conv]
  rfl

variable (G)

@[simp] theorem atOne_input : Point.extend (G.atOne B) (G.input B) = 1 :=
  Point.ext (AlgHom.ext (product_right _ _))

@[simp] theorem atOne_left (p : A →ₐ[K] B) :
    Point.extend (G.atOne B) (G.leftPoint p) = ⟨p⟩ :=
  Point.ext (AlgHom.ext fun a => product_left _ _ (p a))

@[simp] theorem slope_left (v : G.lie) (p : A →ₐ[K] B) :
    (G.slope v).comp (G.leftPoint p).eval.toLinearMap = 0 := by
  ext a
  change Bar.FiniteGroup.slice v.val.lin (p a ⊗ₜ[K] (1 : A)) = 0
  rw [Bar.FiniteGroup.slice_simple, Dual.Primitive.one v.property, zero_smul]

@[simp] theorem slope_one (v : G.lie) :
    (G.slope v).comp (1 : G.Point (B ⊗[K] A)).eval.toLinearMap = 0 := by
  have h : (1 : G.Point (B ⊗[K] A)) = G.leftPoint (1 : G.Point B).eval :=
    (map_one (Point.extend (includeLeft (S := K) (B := A)))).symm
  rw [h, slope_left]

/-- The tangent functional regarded as B-valued. -/
def scalarLie (B : Type) [CommRing B] [Algebra K B] (v : G.lie) : A →ₗ[K] B :=
  (Algebra.ofId K B).toLinearMap.comp v.val.lin

@[simp] theorem slope_input (v : G.lie) :
    (G.slope v).comp (G.input B).eval.toLinearMap = G.scalarLie B v := by
  ext a
  change Bar.FiniteGroup.slice v.val.lin ((1 : B) ⊗ₜ[K] a) = algebraMap K B (v.val.lin a)
  rw [Bar.FiniteGroup.slice_simple, Algebra.smul_def, mul_one]

theorem slope_input_inv [CharP K 2] (v : G.lie) :
    (G.slope v).comp (G.input B)⁻¹.eval.toLinearMap = G.scalarLie B v := by
  have h := slope_point v (G.input B)⁻¹ (G.input B)
  rw [inv_mul_cancel, map_inv, atOne_input, inv_one, slope_one, one_conv, conv_one, slope_input] at h
  exact add_left_cancel (h.symm.trans (twice K (G.scalarLie B v)).symm)

end
end CharTwo.AffineGroup
