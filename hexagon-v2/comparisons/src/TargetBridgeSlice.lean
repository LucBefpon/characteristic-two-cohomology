import TargetBridgeFieldValue

/-! The pullback on a product chart specializes on the actual spectrum
of the chart. Its generic value is the release's field translation. -/
namespace TargetBridge.Generic
open TopologicalSpace PrimeSpectrum LRS CharTwo CharTwo.AffineGroup Char2Atlas QuotAtlas
open PhaseTwo.ManuscriptEmbedding (translate translate_base)
open scoped TensorProduct
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000

variable {K R A Y D L : Type} [Field K] [CommRing R] [Algebra K R] [CommRing A] [Algebra K A]
    [Field L] [Algebra K L] [TopologicalSpace Y] [TopologicalSpace D]
    {P : LRS K Y} {M : LRS K D} {U : Set R} {i : Hom (openSpec K (zariski U)) P}
    {G : AffineGroup K A} {X : G.AlgebraAction R}
    [PreirreducibleSpace Y] [∀ y, IsReduced (P.stalk y)] (g : Generic P) (h : LocallyFT P)
    (b : Binary P (Spec K A) M) (a : Hom M P)

def chartMap (t : Y) : Hom (Spec K (g.T h t)) P :=
  (g.chart h t).fromSpec (AlgHom.id K _)

theorem chartMap_pt (t : Y) (x : PrimeSpectrum (g.T h t)) :
    (g.chartMap h t).pt x = ((g.cover h).charts t).pt x := (g.chart_point h t x).symm

theorem chart_value (t : Y) {V : Opens Y} (s : P.obj V) (x : preimage (g.chartMap h t).cont V) :
    ((g.chartMap h t).onSections g.E V s).val x =
      g.sheaf.gen ⟨(g.chartMap h t).pt x.val,x.property⟩ s := by
  have e : (g.chartMap h t).comp (Spec.map (g.T h t).val) = g.test (AlgHom.id K g.E) :=
    ((g.chart h t).map_comp (AlgHom.id K _) (g.T h t).val).trans
      (g.test_chart h t (AlgHom.id K g.E))
  exact g.field_value (RingHom.id g.E) (fun _ => rfl) e s x

def slice (t : Y) (v : G.Point K) : Hom (Spec K (g.T h t)) P :=
  (g.onProduct h b a t).comp (Spec.map (AffineGroup.specialize (g.T h t) v))

theorem slice_pt (t : Y) (v : G.Point K) (x : PrimeSpectrum (g.T h t)) :
    (g.slice h b a t v).pt x = atGroup b a v ((g.chartMap h t).pt x) :=
  (g.over_at h b a t x v).trans (congrArg (atGroup b a v) (g.chartMap_pt h t x).symm)

variable {b a} (hi : i.IsOpenImmersion) [Algebra R g.E] [IsScalarTower K R g.E]
    (p : g.sheaf.Patch R hi.image)
    (hc : ∀ r, i.pull hi.image (p.coord r) = openSection K (preimage i.cont hi.image) r)
    (ho : (hi.image : Set Y).Nonempty) (he : Equivariant X b a i)

include hc ho he in
theorem product_field (t : Y) (u v : g.E →ₐ[K] L) (s : G.Point L)
    (e : X.point (u.comp (IsScalarTower.toAlgHom K R g.E)) s =
      v.comp (IsScalarTower.toAlgHom K R g.E)) :
    (g.onProduct h b a t).comp (Spec.map (Algebra.TensorProduct.productMap
      (u.comp (g.T h t).val) s.eval)) = g.test v := by
  have k := b.specialize (g.chart h t) (Spec.chart K A) (u.comp (g.T h t).val) s.eval
  rw [g.test_chart h t u] at k
  exact (congrArg (Hom.comp a) k).trans (g.field_action hi p hc ho he u v s e)

variable [IsFractionRing R g.E]

include hc ho he in
theorem slice_value (t : Y) (v : G.Point K) {V : Opens Y}
    (s : P.obj V) (x : preimage (g.slice h b a t v).cont V) :
    ((g.slice h b a t v).onSections g.E V s).val x =
      translate X g.E v (g.sheaf.gen ⟨(g.slice h b a t v).pt x.val,x.property⟩ s) := by
  let l := IsScalarTower.toAlgHom K R g.E
  have e : X.point ((AlgHom.id K g.E).comp l) (base g.E v) = (translate X g.E v).comp l :=
    (point_comp X l v).symm.trans (AlgHom.ext fun r => (translate_base (X := X) (E := g.E) v r).symm)
  have k := g.product_field h hi p hc ho he t (AlgHom.id K g.E) (translate X g.E v) (base g.E v) e
  let T := g.T h t
  have eq := (Spec.chart K (T ⊗[K] A)).map_comp (AffineGroup.specialize T v) T.val
  rw [specialize_comp T.val v] at eq
  have aeq : (g.slice h b a t v).comp (Spec.map T.val) = g.test (translate X g.E v) :=
    (congrArg (Hom.comp (g.onProduct h b a t)) eq).trans k
  exact g.field_value (RingHom.id g.E) (fun _ => rfl) aeq s x

#print axioms chart_value
#print axioms slice_pt
#print axioms product_field
#print axioms slice_value

end
end TargetBridge.Generic
