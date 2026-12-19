import CharTwo.VertexUpperScheme
import CharTwo.ActionPullback

/-! # Restricting a rational algebra action to an actual subgroup scheme -/

noncomputable section

open scoped TensorProduct
open Algebra.TensorProduct

namespace CharTwo.AffineGroup.AlgebraAction

variable {K A B C S : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    [CommRing C] [Algebra K C] [CommRing S] [Algebra K S]
    {G : AffineGroup K A} {H : AffineGroup K C} (X : G.AlgebraAction B) (f : H.Hom G)

theorem actValue_along (p : B →ₐ[K] S) (g : H.Point S) :
    actValue ((Algebra.TensorProduct.map (AlgHom.id K B) f.pull).comp X.ρ) p g =
      X.point p (f.point g) := by
  apply AlgHom.ext
  intro b
  change productMap p g.eval (Algebra.TensorProduct.map (AlgHom.id K B) f.pull (X.ρ b)) =
    productMap p (f.point g).eval (X.ρ b)
  generalize X.ρ b = t
  induction t using TensorProduct.inductionOn with
  | add t s ht hs => rw [map_add,map_add,ht,hs,map_add]
  | tmul b a => rw [Algebra.TensorProduct.map_tmul,productMap_apply_tmul,productMap_apply_tmul]; rfl

def alongHom : H.AlgebraAction B where
  ρ := (Algebra.TensorProduct.map (AlgHom.id K B) f.pull).comp X.ρ
  one p := by rw [X.actValue_along,map_one,X.point_one]
  mul p g h := by
    rw [X.actValue_along,map_mul,X.point_mul,X.actValue_along,X.actValue_along]

theorem alongHom_point (p : B →ₐ[K] S) (g : H.Point S) :
    (X.alongHom f).point p g = X.point p (f.point g) := X.actValue_along f p g

theorem alongHom_action (u : H.Dual) (x : B) :
    (X.alongHom f).rep.action u x = X.rep.action (f.dual u) x :=
  slice_pull f (AlgHom.id K B) u (X.ρ x)

theorem alongHull (U : Subgroup (G.Point K)) (x : B) :
    (X.alongHom (Hull.incl U)).ρ x = Representation.restrictCoefficients U X.rep x := by
  change Algebra.TensorProduct.map (AlgHom.id K B) (Hull.π U) (X.ρ x) =
    TensorProduct.map LinearMap.id (Hull.π U).toLinearMap (X.ρ x)
  generalize X.ρ x = t
  induction t using TensorProduct.inductionOn with
  | add t s ht hs => rw [map_add,map_add,ht,hs]
  | tmul b a => rfl

end CharTwo.AffineGroup.AlgebraAction
