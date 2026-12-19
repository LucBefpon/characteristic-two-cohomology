import CharTwo.AffineAction

/-!
# Recognizing affine group schemes from their functors of points

Start with a group-valued functor on commutative test algebras, and
a representation of the underlying set-valued functor by a coordinate
algebra. No compatibility with a Hopf algebra is assumed. We recover
the coproduct, counit and antipode by evaluation at universal points.
-/
namespace CharTwo
noncomputable section
set_option autoImplicit false
open scoped TensorProduct
open Algebra.TensorProduct

/-- A covariant functor from commutative K-algebras to groups. -/
structure GroupFunctor (K : Type) [Field K] where
  obj : ∀ (R : Type) [CommRing R] [Algebra K R], Type
  group : ∀ (R : Type) [CommRing R] [Algebra K R], Group (obj R)
  map : ∀ {R S : Type} [CommRing R] [Algebra K R] [CommRing S] [Algebra K S],
    (R →ₐ[K] S) → (let _ := group R; let _ := group S; obj R →* obj S)
  id : ∀ (R : Type) [CommRing R] [Algebra K R] (x : obj R),
    map (AlgHom.id K R) x = x
  comp : ∀ {R S T : Type} [CommRing R] [Algebra K R] [CommRing S] [Algebra K S]
    [CommRing T] [Algebra K T] (u : R →ₐ[K] S) (v : S →ₐ[K] T) (x : obj R),
    map (v.comp u) x = map v (map u x)

attribute [instance] GroupFunctor.group

variable {K A B R S : Type} [Field K] [CommRing A] [Algebra K A]
    [CommRing B] [Algebra K B] [CommRing R] [Algebra K R] [CommRing S] [Algebra K S]

namespace GroupFunctor

/-- A representation as a set-valued functor. -/
structure Coordinates (F : GroupFunctor K) (A : Type) [CommRing A] [Algebra K A] where
  chart : ∀ (S : Type) [CommRing S] [Algebra K S], (A →ₐ[K] S) ≃ F.obj S
  natural : ∀ {S T : Type} [CommRing S] [Algebra K S] [CommRing T] [Algebra K T]
    (u : S →ₐ[K] T) (x : A →ₐ[K] S), chart T (u.comp x) = F.map u (chart S x)

namespace Coordinates
open AffineGroup
variable {F : GroupFunctor K} (P : F.Coordinates A)

def coproduct : A →ₐ[K] A ⊗[K] A :=
  (P.chart _).symm (P.chart _ includeLeft * P.chart _ includeRight)

def counit : A →ₐ[K] K := (P.chart K).symm 1

def inverse : A →ₐ[K] A := (P.chart A).symm (P.chart A (AlgHom.id K A))⁻¹

theorem multiply (x y : A →ₐ[K] R) :
    P.chart R ((productMap x y).comp P.coproduct) = P.chart R x * P.chart R y := by
  have hx : (productMap x y).comp includeLeft = x := AlgHom.ext (product_left x y)
  have hy : (productMap x y).comp includeRight = y := AlgHom.ext (product_right x y)
  rw [P.natural,coproduct,Equiv.apply_symm_apply,map_mul,← P.natural,← P.natural,hx,hy]

theorem unit (R : Type) [CommRing R] [Algebra K R] :
    P.chart R ((Algebra.ofId K R).comp P.counit) = 1 := by
  rw [P.natural,counit,Equiv.apply_symm_apply,map_one]

theorem invert (x : A →ₐ[K] R) :
    P.chart R (x.comp P.inverse) = (P.chart R x)⁻¹ := by
  rw [P.natural,inverse,Equiv.apply_symm_apply,map_inv,← P.natural]
  rfl

theorem left_unit :
    (productMap ((Algebra.ofId K A).comp P.counit) (AlgHom.id K A)).comp P.coproduct =
      AlgHom.id K A := by
  apply (P.chart A).injective
  rw [P.multiply,P.unit,one_mul]

theorem right_unit :
    (productMap (AlgHom.id K A) ((Algebra.ofId K A).comp P.counit)).comp P.coproduct =
      AlgHom.id K A := by
  apply (P.chart A).injective
  rw [P.multiply,P.unit,mul_one]

theorem antipode :
    (productMap P.inverse (AlgHom.id K A)).comp P.coproduct =
      (Algebra.ofId K A).comp P.counit := by
  apply (P.chart A).injective
  rw [P.multiply,P.unit,inverse,Equiv.apply_symm_apply,inv_mul_cancel]

theorem associative (x y z : A →ₐ[K] R) :
    (productMap ((productMap x y).comp P.coproduct) z).comp P.coproduct =
    (productMap x ((productMap y z).comp P.coproduct)).comp P.coproduct := by
  apply (P.chart R).injective
  rw [P.multiply,P.multiply,P.multiply,P.multiply,mul_assoc]

/-- Associativity evaluated at the universal triple of points. -/
theorem coassociative (a : A) :
    Algebra.TensorProduct.assoc K K K A A A
        (Algebra.TensorProduct.map P.coproduct (AlgHom.id K A) (P.coproduct a)) =
    Algebra.TensorProduct.map (AlgHom.id K A) P.coproduct (P.coproduct a) := by
  let T := A ⊗[K] (A ⊗[K] A)
  let x : A →ₐ[K] T := includeLeft
  let j : A ⊗[K] A →ₐ[K] T := includeRight
  let y : A →ₐ[K] T := j.comp includeLeft
  let z : A →ₐ[K] T := j.comp includeRight
  have left (t : A ⊗[K] A) :
      Algebra.TensorProduct.assoc K K K A A A
        (Algebra.TensorProduct.map P.coproduct (AlgHom.id K A) t) =
      productMap ((productMap x y).comp P.coproduct) z t := by
    induction t using TensorProduct.inductionOn with
    | add s t hs ht => simp only [map_add,hs,ht]
    | tmul b c =>
      rw [Algebra.TensorProduct.map_tmul,productMap_apply_tmul,AlgHom.comp_apply,AlgHom.id_apply]
      generalize P.coproduct b = u
      induction u using TensorProduct.inductionOn with
      | add s t hs ht => simp only [TensorProduct.add_tmul,map_add,hs,ht,add_mul]
      | tmul b d =>
        rw [assoc_tmul,productMap_apply_tmul]
        change b ⊗ₜ[K] (d ⊗ₜ[K] c) =
          ((b ⊗ₜ[K] (1 : A ⊗[K] A)) * ((1:A) ⊗ₜ[K] (d ⊗ₜ[K] (1:A)))) *
            ((1:A) ⊗ₜ[K] ((1:A) ⊗ₜ[K] c))
        simp only [tmul_mul_tmul,mul_one,one_mul]
  have right (t : A ⊗[K] A) :
      productMap x ((productMap y z).comp P.coproduct) t =
        Algebra.TensorProduct.map (AlgHom.id K A) P.coproduct t := by
    induction t using TensorProduct.inductionOn with
    | add s t hs ht => simp only [map_add,hs,ht]
    | tmul b c =>
      rw [Algebra.TensorProduct.map_tmul,productMap_apply_tmul,AlgHom.comp_apply,AlgHom.id_apply]
      generalize P.coproduct c = u
      induction u using TensorProduct.inductionOn with
      | add s t hs ht => simp only [TensorProduct.tmul_add,map_add,hs,ht,mul_add]
      | tmul b' d =>
        rw [productMap_apply_tmul]
        change (b ⊗ₜ[K] (1 : A ⊗[K] A)) *
          (((1:A) ⊗ₜ[K] (b' ⊗ₜ[K] (1:A))) * ((1:A) ⊗ₜ[K] ((1:A) ⊗ₜ[K] d))) =
            b ⊗ₜ[K] (b' ⊗ₜ[K] d)
        simp only [tmul_mul_tmul,mul_one,one_mul]
  exact (left _).trans ((DFunLike.congr_fun (P.associative x y z) a).trans (right _))

/-- The group in coordinates associated to a represented group functor. -/
def groupScheme : AffineGroup K A where
  Δ := P.coproduct
  ε := P.counit
  σ := P.inverse
  coassoc := P.coassociative
  counit_left a := DFunLike.congr_fun P.left_unit a
  counit_right a := DFunLike.congr_fun P.right_unit a
  antipode a := DFunLike.congr_fun P.antipode a

def points (R : Type) [CommRing R] [Algebra K R] : P.groupScheme.Point R ≃* F.obj R where
  toFun x := P.chart R x.eval
  invFun x := ⟨(P.chart R).symm x⟩
  left_inv p := Point.ext ((P.chart R).symm_apply_apply p.eval)
  right_inv x := (P.chart R).apply_symm_apply x
  map_mul' p q := P.multiply p.eval q.eval

theorem points_natural (u : R →ₐ[K] S) (p : P.groupScheme.Point R) :
    P.points S (Point.extend u p) = F.map u (P.points R p) := P.natural u p.eval

end Coordinates
end GroupFunctor
end
end CharTwo

