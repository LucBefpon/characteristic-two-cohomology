import Mathlib.RingTheory.TensorProduct.Maps
import Mathlib.RingTheory.FiniteType

/-!
# Affine group schemes over a field, in coordinates

`AffineGroup K A` is the commutative Hopf algebra presentation on the
coordinate algebra `A`. The group represented here need not be abelian.
No hypotheses about representations or smoothness enter this definition.
-/
namespace CharTwo
open scoped TensorProduct
open Algebra.TensorProduct
noncomputable section
set_option autoImplicit false

structure AffineGroup (K A : Type) [Field K] [CommRing A] [Algebra K A] where
  Δ : A →ₐ[K] A ⊗[K] A
  ε : A →ₐ[K] K
  σ : A →ₐ[K] A
  coassoc : ∀ x, Algebra.TensorProduct.assoc K K K A A A ((Algebra.TensorProduct.map Δ (AlgHom.id K A)) (Δ x)) =
    Algebra.TensorProduct.map (AlgHom.id K A) Δ (Δ x)
  counit_left : ∀ x, productMap ((Algebra.ofId K A).comp ε) (AlgHom.id K A) (Δ x) = x
  counit_right : ∀ x, productMap (AlgHom.id K A) ((Algebra.ofId K A).comp ε) (Δ x) = x
  antipode : ∀ x, productMap σ (AlgHom.id K A) (Δ x) = algebraMap K A (ε x)

variable {K A B C R : Type} [Field K] [CommRing A] [Algebra K A]
  [CommRing B] [Algebra K B] [CommRing C] [Algebra K C] [CommRing R] [Algebra K R]

namespace AffineGroup

def pair (f : A →ₗ[K] R) (g : B →ₗ[K] R) : A ⊗[K] B →ₗ[K] R :=
  (LinearMap.mul' K R).comp (TensorProduct.map f g)

@[simp] theorem pair_tmul (f : A →ₗ[K] R) (g : B →ₗ[K] R) (x : A) (y : B) :
    pair f g (x ⊗ₜ[K] y) = f x * g y := by
  rw [pair, LinearMap.comp_apply, TensorProduct.map_tmul]
  rfl

theorem pair_productMap (f : A →ₐ[K] R) (g : B →ₐ[K] R) (t : A ⊗[K] B) :
    pair f.toLinearMap g.toLinearMap t = productMap f g t := by
  induction t using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add, map_add, hx, hy]
  | tmul x y => rw [pair_tmul, productMap_apply_tmul]; rfl

theorem pair_assoc (f : A →ₗ[K] R) (g : B →ₗ[K] R) (h : C →ₗ[K] R)
    (t : (A ⊗[K] B) ⊗[K] C) :
    pair (pair f g) h t = pair f (pair g h) (Algebra.TensorProduct.assoc K K K A B C t) := by
  induction t using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul t z =>
    induction t using TensorProduct.inductionOn with
    | add x y hx hy => simp only [TensorProduct.add_tmul, map_add, hx, hy]
    | tmul x y => simp only [assoc_tmul, pair_tmul, mul_assoc]

theorem pair_map {A' B' : Type} [CommRing A'] [Algebra K A'] [CommRing B'] [Algebra K B']
    (f : A' →ₗ[K] R) (g : B' →ₗ[K] R) (a : A →ₐ[K] A') (b : B →ₐ[K] B') (t : A ⊗[K] B) :
    pair f g (Algebra.TensorProduct.map a b t) =
      pair (f.comp a.toLinearMap) (g.comp b.toLinearMap) t := by
  induction t using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul x y => rw [Algebra.TensorProduct.map_tmul, pair_tmul, pair_tmul]; rfl

variable (G : AffineGroup K A)

/-- Convolution on linear maps. -/
def conv (f g : A →ₗ[K] R) : A →ₗ[K] R := (pair f g).comp G.Δ.toLinearMap

theorem conv_apply (f g : A →ₗ[K] R) (x : A) : G.conv f g x = pair f g (G.Δ x) := rfl

theorem conv_assoc (f g h : A →ₗ[K] R) : G.conv (G.conv f g) h = G.conv f (G.conv g h) := by
  apply LinearMap.ext
  intro x
  calc
    _ = pair (pair f g) h (Algebra.TensorProduct.map G.Δ (AlgHom.id K A) (G.Δ x)) :=
      (pair_map _ _ _ _ _).symm
    _ = pair f (pair g h) (Algebra.TensorProduct.map (AlgHom.id K A) G.Δ (G.Δ x)) := by
      rw [pair_assoc, G.coassoc]
    _ = _ := pair_map _ _ _ _ _

theorem conv_one_mul (f : A →ₗ[K] R) :
    G.conv ((Algebra.ofId K R).comp G.ε).toLinearMap f = f := by
  apply LinearMap.ext
  intro x
  rw [conv_apply]
  conv_rhs => rw [← G.counit_left x]
  generalize G.Δ x = t
  induction t using TensorProduct.inductionOn with
  | add a b ha hb => simp only [map_add, ha, hb]
  | tmul a b =>
    rw [pair_tmul, productMap_apply_tmul]
    change algebraMap K R (G.ε a) * f b = f (algebraMap K A (G.ε a) * b)
    rw [← Algebra.smul_def, ← Algebra.smul_def, map_smul]

theorem conv_mul_one (f : A →ₗ[K] R) :
    G.conv f ((Algebra.ofId K R).comp G.ε).toLinearMap = f := by
  apply LinearMap.ext
  intro x
  rw [conv_apply]
  conv_rhs => rw [← G.counit_right x]
  generalize G.Δ x = t
  induction t using TensorProduct.inductionOn with
  | add a b ha hb => simp only [map_add, ha, hb]
  | tmul a b =>
    rw [pair_tmul, productMap_apply_tmul, mul_comm, mul_comm ((AlgHom.id K A) a)]
    change algebraMap K R (G.ε b) * f a = f (algebraMap K A (G.ε b) * a)
    rw [← Algebra.smul_def, ← Algebra.smul_def, map_smul]

/-- Functor of points on commutative test algebras. -/
@[ext] structure Point (G : AffineGroup K A) (R : Type) [CommRing R] [Algebra K R] where
  eval : A →ₐ[K] R

namespace Point
variable {G}

instance : One (G.Point R) := ⟨⟨(Algebra.ofId K R).comp G.ε⟩⟩
instance : Mul (G.Point R) := ⟨fun x y => ⟨(productMap x.eval y.eval).comp G.Δ⟩⟩
instance : Inv (G.Point R) := ⟨fun x => ⟨x.eval.comp G.σ⟩⟩

@[simp] theorem one_eval (a : A) :
    (1 : G.Point R).eval a = algebraMap K R (G.ε a) := rfl

theorem mul_eval (x y : G.Point R) (a : A) :
    (x * y).eval a = productMap x.eval y.eval (G.Δ a) := rfl

@[simp] theorem inv_eval (x : G.Point R) (a : A) :
    x⁻¹.eval a = x.eval (G.σ a) := rfl

theorem mul_lin (x y : G.Point R) :
    (x * y).eval.toLinearMap = G.conv x.eval.toLinearMap y.eval.toLinearMap :=
  LinearMap.ext fun a => (pair_productMap _ _ (G.Δ a)).symm

theorem ext_lin {x y : G.Point R} (h : x.eval.toLinearMap = y.eval.toLinearMap) : x = y :=
  Point.ext (AlgHom.ext fun a => LinearMap.congr_fun h a)

instance : Group (G.Point R) where
  mul_assoc x y z := by
    apply ext_lin
    rw [mul_lin, mul_lin, mul_lin, mul_lin, G.conv_assoc]
  one_mul x := ext_lin ((mul_lin _ _).trans (G.conv_one_mul _))
  mul_one x := ext_lin ((mul_lin _ _).trans (G.conv_mul_one _))
  inv_mul_cancel x := by
    apply Point.ext
    apply AlgHom.ext
    intro a
    rw [mul_eval, one_eval, ← x.eval.commutes, ← G.antipode]
    generalize G.Δ a = t
    induction t using TensorProduct.inductionOn with
    | add a b ha hb => simp only [map_add, ha, hb]
    | tmul a b => rw [productMap_apply_tmul, productMap_apply_tmul, map_mul]; rfl

/-- Change of test algebra. -/
def extend (f : R →ₐ[K] B) : G.Point R →* G.Point B where
  toFun x := ⟨f.comp x.eval⟩
  map_one' := Point.ext (AlgHom.ext fun a => f.commutes (G.ε a))
  map_mul' x y := by
    apply Point.ext
    apply AlgHom.ext
    intro a
    change f ((x * y).eval a) =
      productMap (f.comp x.eval) (f.comp y.eval) (G.Δ a)
    rw [mul_eval]
    generalize G.Δ a = t
    induction t using TensorProduct.inductionOn with
    | add a b ha hb => simp only [map_add, ha, hb]
    | tmul a b => rw [productMap_apply_tmul, map_mul, productMap_apply_tmul]; rfl

@[simp] theorem extend_eval (f : R →ₐ[K] B) (x : G.Point R) (a : A) :
    (extend f x).eval a = f (x.eval a) := rfl

@[simp] theorem extend_extend (f : R →ₐ[K] B) (g : B →ₐ[K] C) (x : G.Point R) :
    extend g (extend f x) = extend (g.comp f) x := rfl

end Point

/-- Tautological point with values in the coordinate algebra. -/
def generic : G.Point A := ⟨AlgHom.id K A⟩

@[simp] theorem generic_eval (a : A) : G.generic.eval a = a := rfl

@[simp] theorem extend_generic (x : G.Point R) : Point.extend x.eval G.generic = x := rfl

theorem involutive : Function.Involutive G.σ := by
  intro a
  exact congrArg (fun x : G.Point A => x.eval a) (inv_inv G.generic)

@[simp] theorem counit_inv (a : A) : G.ε (G.σ a) = G.ε a :=
  congrArg (fun x : G.Point K => x.eval a) inv_one

/-- The identity ideal of the algebraic group. -/
def m : Ideal A := RingHom.ker G.ε

@[simp] theorem mem_m (a : A) : a ∈ G.m ↔ G.ε a = 0 := Iff.rfl

end AffineGroup
end
end CharTwo
