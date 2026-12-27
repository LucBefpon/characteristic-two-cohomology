import CharTwo.VertexSchemeBase

/-!
# Eigenfunctions on all test schemes after scalar extension
-/
namespace CharTwo.AffineGroup.AlgebraAction
open scoped TensorProduct
open Algebra.TensorProduct
noncomputable section
set_option autoImplicit false

variable {K A B S R : Type} [Field K] [CommRing A] [Algebra K A]
    [CommRing B] [Algebra K B] [CommRing S] [Algebra K S]
    [CommRing R] [Algebra K R] {G : AffineGroup K A} (X : G.AlgebraAction B)

theorem extension_value (e : S →ₐ[K] R) (p : B →ₐ[K] R) (x : S ⊗[K] B) :
    productMap e p x = LinearMap.liftBaseChange R p.toLinearMap
      (TensorProduct.map e.toLinearMap LinearMap.id x) := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add,hx,hy]
  | tmul s b =>
    rw [productMap_apply_tmul,TensorProduct.map_tmul,LinearMap.liftBaseChange_tmul]
    rfl

theorem extension_universal (x : R ⊗[K] B) :
    LinearMap.liftBaseChange (R ⊗[K] B) (includeRight : B →ₐ[K] R ⊗[K] B).toLinearMap
      (TensorProduct.map (includeLeft : R →ₐ[K] R ⊗[K] B).toLinearMap LinearMap.id x) = x := by
  rw [←extension_value]
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add,hx,hy]
  | tmul r b =>
    rw [productMap_apply_tmul]
    change (r ⊗ₜ[K] (1 : B)) * ((1 : R) ⊗ₜ[K] b) = r ⊗ₜ[K] b
    rw [tmul_mul_tmul,mul_one,one_mul]

theorem extension_point (e : S →ₐ[K] R) (p : B →ₐ[K] R) (g : G.Point R) (x : S ⊗[K] B) :
    productMap e (X.point p g) x = LinearMap.liftBaseChange R p.toLinearMap
      (X.rep.onTest R g (TensorProduct.map e.toLinearMap LinearMap.id x)) := by
  rw [X.testValue,extension_value]

theorem extension_detect (e : S →ₐ[K] R) (g : G.Point R) (x : S ⊗[K] B) :
    productMap ((includeLeft : R →ₐ[K] R ⊗[K] B).comp e)
      (X.point includeRight (Point.extend includeLeft g)) x =
        X.rep.onTest R g (TensorProduct.map e.toLinearMap LinearMap.id x) := by
  let i : R →ₐ[K] R ⊗[K] B := includeLeft
  have he : TensorProduct.map (i.comp e).toLinearMap LinearMap.id x =
      TensorProduct.map i.toLinearMap LinearMap.id
        (TensorProduct.map e.toLinearMap LinearMap.id x) := by
    induction x using TensorProduct.inductionOn with
    | add x y hx hy => simp only [map_add,hx,hy]
    | tmul r b => rfl
  rw [X.extension_point,he,←Representation.onTest_natural,extension_universal]

theorem eigenOver_test (H : Subgroup (G.Point K)) (c : Hull.Coord H) (x : S ⊗[K] B) :
    X.rep.EigenOver H c x ↔
      ∀ (R : Type) [CommRing R] [Algebra K R] (e : S →ₐ[K] R) (p : B →ₐ[K] R)
          (g : (Hull.scheme H).Point R),
        productMap e (X.point p ((Hull.incl H).point g)) x = g.eval c * productMap e p x := by
  constructor
  · intro h R _ _ e p g
    rw [X.extension_point,h R e g,map_smul,smul_eq_mul,←extension_value]
  intro h R _ _ e g
  let i : R →ₐ[K] R ⊗[K] B := includeLeft
  have ht := h _ (i.comp e) includeRight (Point.extend i g)
  have h₁ : (Hull.incl H).point (Point.extend i g) = Point.extend i ((Hull.incl H).point g) := rfl
  have h₂ : productMap (i.comp e) (includeRight : B →ₐ[K] R ⊗[K] B) x =
      TensorProduct.map e.toLinearMap LinearMap.id x := by
    clear h ht
    induction x using TensorProduct.inductionOn with
    | add x y hx hy => rw [map_add,hx,hy,map_add]
    | tmul s b =>
      rw [productMap_apply_tmul,TensorProduct.map_tmul]
      change (e s ⊗ₜ[K] (1 : B)) * ((1 : R) ⊗ₜ[K] b) = e s ⊗ₜ[K] b
      rw [tmul_mul_tmul,mul_one,one_mul]
  rw [h₁,X.extension_detect,h₂] at ht
  rw [ht,Algebra.smul_def]
  rfl

end
end CharTwo.AffineGroup.AlgebraAction
