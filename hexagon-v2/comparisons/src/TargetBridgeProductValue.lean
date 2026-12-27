import TargetBridgeRational
import TargetBridgeSlice

/-! The atlas rational formula holds for the very morphism obtained
from the global action, on every section of every product chart. -/
namespace TargetBridge.Generic
open TopologicalSpace PrimeSpectrum LRS CharTwo Char2Atlas QuotAtlas Algebra.TensorProduct
open scoped TensorProduct
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1060000
set_option synthInstance.maxHeartbeats 145000

variable {K R A Y D : Type} [Field K] [CommRing R] [Algebra K R] [CommRing A] [Algebra K A]
    [TopologicalSpace Y] [TopologicalSpace D] {P : LRS K Y} {M : LRS K D}
    {U : Set R} {i : Hom (openSpec K (zariski U)) P} {G : AffineGroup K A}
    {X : G.AlgebraAction R} [PreirreducibleSpace Y] [∀ y, IsReduced (P.stalk y)]
    (g : Generic P) (h : LocallyFT P) {b : Binary P (Spec K A) M} {a : Hom M P}
    (hi : i.IsOpenImmersion) [Algebra R g.E] [IsScalarTower K R g.E] [IsFractionRing R g.E]
    [IsDomain (g.E ⊗[K] A)] (p : g.sheaf.Patch R hi.image)
    (hc : ∀ r, i.pull hi.image (p.coord r) = openSection K (preimage i.cont hi.image) r)
    (ho : (hi.image : Set Y).Nonempty) (he : Equivariant X b a i)
    (t : Y) [IsDomain (g.T h t ⊗[K] A)]

include hc ho he in
theorem product_value {V : Opens Y} (s : P.obj V) (x : preimage (g.onProduct h b a t).cont V) :
    Product.intoField (g.T h t) A
      (((g.onProduct h b a t).onSections (FractionRing (g.T h t ⊗[K] A)) V s).val x) =
      Product.rational X g.E (g.sheaf.gen ⟨(g.onProduct h b a t).pt x.val,x.property⟩ s) := by
  have e := g.product_field h hi p hc ho he t (TensorTest.left K g.E A)
    (TensorTest.rational X g.E) (TensorTest.right g.E G) (TensorTest.point X)
  exact g.field_value (Product.intoField (g.T h t) A)
    (fun r => (Product.intoField_base r).trans (TensorTest.eval G (g.T h t).val r).symm) e s x

include hc ho he in
theorem product_agrees :
    ((g.onProduct h b a t).toRinged (FractionRing (g.T h t ⊗[K] A)) g h).Agrees
      p.identification (Product.intoField (g.T h t) A) (Product.rational X g.E) := by
  let T := g.T h t
  let f := g.onProduct h b a t
  let Q := FractionRing (T ⊗[K] A)
  let u := TensorTest.left K g.E A
  let l := productMap (u.comp T.val) (TensorTest.right g.E G).eval
  have e := g.product_field h hi p hc ho he t u (TensorTest.rational X g.E)
    (TensorTest.right g.E G) (TensorTest.point X)
  let q := (Spec.map l).pt ⊥
  have eq : f.pt q = g.η := congrArg (fun m => Hom.pt m ⊥) e
  have m : f.pt q ∈ hi.image := eq.symm ▸ generic_mem g.point ho
  refine ⟨q,m,fun r => ?_⟩
  have e' := ((g.cover h).coords p r).symm
  have k := (congrArg ((f.toRinged Q g h).app hi.image) e').trans
    (f.toRinged_app Q g h hi.image (p.coord r))
  have v := g.product_value h hi p hc ho he t (p.coord r) ⟨q,m⟩
  exact (congrArg (Product.intoField T A) (congrFun (congrArg Subtype.val k) ⟨q,m⟩)).trans
    (v.trans (congrArg (Product.rational X g.E) (p.value ho r)))

#print axioms product_value
#print axioms product_agrees

end
end TargetBridge.Generic
