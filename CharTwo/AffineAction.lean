import CharTwo.FrobeniusFactors

/-!
# Rational actions on affine coordinate algebras

We use right actions on test points, so functions carry a left action.
In particular the point g acts on a class function's argument by
x ↦ g⁻¹ x g. Laws are checked on all test algebras, and imply the
coaction axioms of the associated rational representation.
-/
namespace CharTwo.AffineGroup
open scoped TensorProduct
open Algebra.TensorProduct
noncomputable section
set_option autoImplicit false
variable {K A B R S : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
  [CommRing R] [Algebra K R] [CommRing S] [Algebra K S] {G : AffineGroup K A}

def actValue (ρ : B →ₐ[K] B ⊗[K] A) (p : B →ₐ[K] R) (g : G.Point R) :
    B →ₐ[K] R := (productMap p g.eval).comp ρ

structure AlgebraAction (G : AffineGroup K A) (B : Type) [CommRing B] [Algebra K B] where
  ρ : B →ₐ[K] B ⊗[K] A
  one : ∀ {R : Type} [CommRing R] [Algebra K R] (p : B →ₐ[K] R),
    actValue ρ p (1 : G.Point R) = p
  mul : ∀ {R : Type} [CommRing R] [Algebra K R] (p : B →ₐ[K] R) (g h : G.Point R),
    actValue ρ p (g*h) = actValue ρ (actValue ρ p g) h

theorem product_apply (p : B →ₐ[K] R) (q : A →ₐ[K] R) (f : R →ₐ[K] S)
    (t : B ⊗[K] A) :
    f (productMap p q t) = productMap (f.comp p) (f.comp q) t := by
  induction t using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul a b => rw [productMap_apply_tmul, map_mul, productMap_apply_tmul]; rfl

theorem product_left (p : B →ₐ[K] R) (q : A →ₐ[K] R) (x : B) :
    productMap p q (includeLeft (S := K) x) = p x := by
  rw [includeLeft_apply, productMap_apply_tmul, map_one, mul_one]

theorem product_right (p : B →ₐ[K] R) (q : A →ₐ[K] R) (x : A) :
    productMap p q (includeRight x) = q x := by
  rw [includeRight_apply, productMap_apply_tmul, map_one, one_mul]

namespace AlgebraAction
variable (X : G.AlgebraAction B)

/-- The induced right action on test points. -/
def point (p : B →ₐ[K] R) (g : G.Point R) : B →ₐ[K] R := actValue X.ρ p g

theorem point_def (p : B →ₐ[K] R) (g : G.Point R) (b : B) :
    X.point p g b = productMap p g.eval (X.ρ b) := rfl

@[simp] theorem point_one (p : B →ₐ[K] R) : X.point p 1 = p := X.one p

theorem point_mul (p : B →ₐ[K] R) (g h : G.Point R) :
    X.point p (g*h) = X.point (X.point p g) h := X.mul p g h

theorem point_extend (p : B →ₐ[K] R) (g : G.Point R) (f : R →ₐ[K] S) :
    f.comp (X.point p g) = X.point (f.comp p) (Point.extend f g) :=
  AlgHom.ext fun _ => product_apply p g.eval f _

theorem point_universal :
    X.point (includeLeft (B := A)) (⟨includeRight⟩ : G.Point (B ⊗[K] A)) = X.ρ := by
  apply AlgHom.ext
  intro b
  rw [point_def]
  generalize X.ρ b = t
  induction t using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add, hx, hy]
  | tmul b a =>
    rw [productMap_apply_tmul]
    change b ⊗ₜ[K] (1 : A) * ((1 : B) ⊗ₜ[K] a) = _
    rw [tmul_mul_tmul, mul_one, one_mul]

theorem counit (b : B) : Bar.FiniteGroup.slice G.ε.toLinearMap (X.ρ b) = b := by
  have he := DFunLike.congr_fun (X.point_one (AlgHom.id K B)) b
  rw [point_def] at he
  refine Eq.trans ?_ he
  generalize X.ρ b = t
  induction t using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add, map_add, hx, hy]
  | tmul b a =>
    rw [Bar.FiniteGroup.slice_simple, productMap_apply_tmul, Point.one_eval, AlgHom.id_apply,
        Algebra.smul_def, mul_comm]
    rfl

theorem coassoc (b : B) :
    TensorProduct.map X.ρ.toLinearMap LinearMap.id (X.ρ b) =
      (TensorProduct.assoc K B A A).symm (TensorProduct.map LinearMap.id G.Δ.toLinearMap (X.ρ b)) := by
  let T := (B ⊗[K] A) ⊗[K] A
  let j : B ⊗[K] A →ₐ[K] T := includeLeft
  let p : B →ₐ[K] T := j.comp includeLeft
  let x : G.Point T := ⟨j.comp includeRight⟩
  let y : G.Point T := ⟨includeRight⟩
  have he : X.point p x = j.comp X.ρ := by
    rw [← X.point_universal, X.point_extend]
    rfl
  have hl : X.point (X.point p x) y b =
      TensorProduct.map X.ρ.toLinearMap LinearMap.id (X.ρ b) := by
    rw [he, point_def]
    generalize X.ρ b = t
    induction t using TensorProduct.inductionOn with
    | add t s ht hs => rw [map_add, ht, hs, map_add]
    | tmul c a =>
      rw [productMap_apply_tmul, TensorProduct.map_tmul]
      change (X.ρ c ⊗ₜ[K] (1 : A)) * ((1 : B ⊗[K] A) ⊗ₜ[K] a) = X.ρ c ⊗ₜ[K] a
      rw [tmul_mul_tmul, mul_one, one_mul]
  rw [← hl, ← point_mul, point_def]
  generalize X.ρ b = t
  induction t using TensorProduct.inductionOn with
  | add t s ht hs => rw [map_add, ht, hs, map_add, map_add]
  | tmul b a =>
    rw [productMap_apply_tmul, Point.mul_eval, TensorProduct.map_tmul, AlgHom.toLinearMap_apply]
    generalize G.Δ a = t
    induction t using TensorProduct.inductionOn with
    | add t s ht hs => rw [map_add, mul_add, ht, hs, TensorProduct.tmul_add, map_add]
    | tmul a c =>
      rw [productMap_apply_tmul, TensorProduct.assoc_symm_tmul]
      change ((b ⊗ₜ[K] (1 : A)) ⊗ₜ[K] (1 : A)) *
        ((((1 : B) ⊗ₜ[K] a) ⊗ₜ[K] (1 : A)) * ((1 : B ⊗[K] A) ⊗ₜ[K] c)) =
          (b ⊗ₜ[K] a) ⊗ₜ[K] c
      rw [tmul_mul_tmul, mul_one, one_mul, tmul_mul_tmul, tmul_mul_tmul,
        mul_one, one_mul, one_mul]

def rep : G.Representation B := ⟨X.ρ.toLinearMap, X.counit, X.coassoc⟩

/-- The action on functions, evaluated at a ground-field point. -/
def act (g : G.Point K) : B →ₐ[K] B := X.point (AlgHom.id K B) (base B g)

theorem act_apply (g : G.Point K) (b : B) :
    X.act g b = X.rep.action (Dual.ofLin G g.eval.toLinearMap) b := by
  rw [act, point_def, Bar.FiniteGroup.Comodule.action_apply]
  change _ = Bar.FiniteGroup.slice g.eval.toLinearMap (X.ρ b)
  generalize X.ρ b = t
  induction t using TensorProduct.inductionOn with
  | add t s ht hs => rw [map_add, ht, hs, map_add]
  | tmul b a =>
    rw [productMap_apply_tmul, Bar.FiniteGroup.slice_simple, Algebra.smul_def, mul_comm]
    rfl

@[simp] theorem act_one : X.act 1 = AlgHom.id K B := by rw [act, base_one, point_one]

theorem act_mul (g h : G.Point K) : X.act (g*h) = (X.act g).comp (X.act h) := by
  rw [act, base_mul, point_mul, act, act, point_extend, extend_base]
  rfl

end AlgebraAction
end
end CharTwo.AffineGroup
