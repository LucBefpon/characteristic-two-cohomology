import PhaseTwo.CoverHopfTensor
import CharTwo.VertexSchemeHom

/-!
# Recover a ground group-scheme morphism from regular geometric values

Separation is required after extending scalars. The original field need
not be infinite. The coproduct identity is checked on geometric pairs.
-/
namespace PhaseTwo.SplitField
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.Lattice
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 650000
open Algebra.TensorProduct
variable {K L A : Type} [Field K] [Field L] [Algebra K L] [CommRing A] [Algebra K A]
variable {G : AffineGroup K A}
variable {B : Type} [CommRing B] [Algebra K B] {H : AffineGroup K B}

variable (hd : (G.extendField L).separating)
include hd

theorem geometric_ext {x y : A} (h : ∀ g : G.Point L, g.eval x = g.eval y) : x = y :=
  (Scalar.Extends.original K L A).injective (hd (fun g => h (G.restrictPoint L L g)))

theorem geometric_square {x y : A ⊗[K] A}
    (h : ∀ g u : G.Point L, productMap g.eval u.eval x = productMap g.eval u.eval y) :
    x = y := by
  have hi : Function.Injective (Scalar.tensor K L A A) :=
    (CoverHopf.square (Scalar.Extends.original K L A)).injective
  apply hi
  apply hd.product_ext
  intro g u
  rw [Scalar.tensor_product,Scalar.tensor_product]
  exact h (G.restrictPoint L L g) (G.restrictPoint L L u)

theorem morphism (f : G.Point L →* H.Point L)
    (hr : ∀ b, ∃ a, ∀ x, (x : G.Point L).eval a = (f x).eval b) :
    ∃ φ : G.Hom H, ∀ x : G.Point L, φ.point x = f x := by
  choose v hv using hr
  let p : B →ₐ[K] A := {
    toFun := v
    map_one' := geometric_ext hd fun x => by rw [hv,map_one,map_one]
    map_mul' a b := geometric_ext hd fun x => by rw [hv,map_mul,map_mul,hv,hv]
    map_zero' := geometric_ext hd fun x => by rw [hv,map_zero,map_zero]
    map_add' a b := geometric_ext hd fun x => by rw [hv,map_add,map_add,hv,hv]
    commutes' c := geometric_ext hd fun x => by rw [hv,AlgHom.commutes,AlgHom.commutes] }
  have hp (x : G.Point L) (a : B) : x.eval (p a) = (f x).eval a := hv a x
  have hc (a : B) : G.Δ (p a) = Algebra.TensorProduct.map p p (H.Δ a) := by
    apply geometric_square hd
    intro g u
    rw [← Point.mul_eval,hp,map_mul,Point.mul_eval]
    generalize H.Δ a = t
    induction t using TensorProduct.inductionOn with
    | add a b ha hb => simp only [map_add,ha,hb]
    | tmul a b =>
      rw [productMap_apply_tmul,Algebra.TensorProduct.map_tmul,productMap_apply_tmul,hp,hp]
  exact ⟨Hom.ofComul p hc,fun x => Point.ext (AlgHom.ext (hp x))⟩

end
end PhaseTwo.SplitField
