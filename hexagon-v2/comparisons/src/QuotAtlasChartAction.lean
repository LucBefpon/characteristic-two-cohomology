import QuotAtlasCharted
import QuotAtlasSpaceAction
import Char2AtlasProductMorphism

/-! A product morphism for each actual chart. The test defining it is
the universal point over T ⊗ K[G] translated by the universal group
element. Its generic formula is the one used in the atlas comparison. -/
namespace QuotAtlas
open TopologicalSpace PrimeSpectrum Char2Atlas CharTwo CharTwo.AffineGroup CharTwo.OrbitOpen
open Algebra.TensorProduct
open scoped TensorProduct
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 930000

variable {K R A E : Type} [Field K] [CommRing R] [Algebra K R] [CommRing A] [Algebra K A]
    [Field E] [Algebra K E] [Algebra R E] [IsScalarTower K R E] [IsFractionRing R E]
    {G : AffineGroup K A} {j : R →ₐ[K] A} {X : G.AlgebraAction R}
    {J : G.SubgroupEquations} {hc : Covers j (charts j)}
    (T : Subalgebra K E) [Algebra R T] [IsScalarTower K R T] [IsScalarTower R T E]
    [IsDomain (E ⊗[K] A)]

theorem chart_coact (X : G.AlgebraAction R) (r : R) :
    Product.chart T A (Algebra.TensorProduct.map (IsScalarTower.toAlgHom K R T)
      (AlgHom.id K A) (X.ρ r)) = Product.rational X E (algebraMap R E r) := by
  have eq : (Algebra.TensorProduct.map T.val (AlgHom.id K A)).comp
      (Algebra.TensorProduct.map (IsScalarTower.toAlgHom K R T) (AlgHom.id K A)) =
      Algebra.TensorProduct.map (IsScalarTower.toAlgHom K R E) (AlgHom.id K A) := by
    apply Algebra.TensorProduct.ext'
    intro x a
    change (algebraMap T E (algebraMap R T x)) ⊗ₜ[K] a = (algebraMap R E x) ⊗ₜ[K] a
    rw [←IsScalarTower.algebraMap_apply]
  rw [Product.rational_base]
  change algebraMap (E ⊗[K] A) (FractionRing (E ⊗[K] A))
    (((Algebra.TensorProduct.map T.val (AlgHom.id K A)).comp
      (Algebra.TensorProduct.map (IsScalarTower.toAlgHom K R T) (AlgHom.id K A))) (X.ρ r)) = _
  rw [eq]
  rfl

theorem chart_action (m : Homogeneous J (parameter G hc)) (hj : X.Equivariant G.leftRegular j)
    {b : R} (hb : b ∈ charts j) [IsLocalization.Away b T] :
    Product.HasMap X (openId (Base.rings K R E) (zariski (charts j))) T := by
  let := Product.chartDomain T A
  let t := Algebra.TensorProduct.map (IsScalarTower.toAlgHom K R T) (AlgHom.id K A)
  have hu : IsUnit (IsScalarTower.toAlgHom K R T b) := IsLocalization.Away.algebraMap_isUnit b
  have he : Covers (IsScalarTower.toAlgHom K R T) (charts j) :=
    Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span ⟨b,hb,rfl⟩) hu
  have ht : Covers t (overGroup G (charts j)) := by
    apply (prod_cover _).mpr
    rw [map_comp_includeLeft]
    exact he.comp _
  let p := (rightAction m).app ⟨t,ht⟩
  let F := representedOpen E (FractionRing (T ⊗[K] A)) (charts j) p
  refine ⟨F,⊥,trivial,fun r => ?_⟩
  change Product.intoField T A ((F.app ⊤ (openCoord K E (charts j) r)).val ⟨⊥,trivial⟩) = _
  have hf := represented_coords (E := E) (Q := FractionRing (T ⊗[K] A)) p ⊥ r
  change (F.app ⊤ (openCoord K E (charts j) r)).val ⟨⊥,trivial⟩ =
    algebraMap (T ⊗[K] A) _ (p.val r) at hf
  have hp : p.val = t.comp X.ρ := action_test m hj ⟨t,ht⟩
  rw [hf,Product.intoField_base,hp]
  exact chart_coact T X r

#print axioms chart_coact
#print axioms chart_action

end
end QuotAtlas
