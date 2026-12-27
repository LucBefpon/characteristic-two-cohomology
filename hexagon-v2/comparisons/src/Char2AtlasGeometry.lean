import Char2AtlasProductMorphism
import Char2AtlasComparison

/-!
Apply the uniform geometric conclusions using just the maps of the product
charts. Their specializations and uniqueness are consequences, not hypotheses.
-/
namespace Char2Atlas
open TopologicalSpace CharTwo CharTwo.AffineGroup
noncomputable section
set_option autoImplicit false

variable {K E Y ι A R : Type} [Field K] [Field E] [Algebra K E] [TopologicalSpace Y]
    [CommRing A] [Algebra K A] [CommRing R] [Algebra K R]
    {G : AffineGroup K A} {X : G.AlgebraAction R} {red : G.Reductive}
    [Algebra R E] [IsScalarTower K R E] [IsFractionRing R E]
    [PreirreducibleSpace Y] {L : Y → Subalgebra K E} {T : ι → Subalgebra K E}
    [∀ i, IsFractionRing (T i) E] [∀ i, Algebra.FiniteType K (T i)]
    [∀ i, IsIntegrallyClosed (T i)] {O : Opens Y} [CharP K 2] [Algebra.FiniteType K A]

theorem Every.of_maps
    {P : ∀ (Z : Type) [TopologicalSpace Z] (M : Z → Subalgebra K E)
      [∀ z, IsLocalRing (M z)] (U : Opens Z),
      Identification M (Base.rings K R E) U → Action X M → Prop}
    (h : Every red X E P) (c : ∀ i, Affine L (T i)) (cover : ∀ y, ∃ i, y ∈ (c i).domain)
    (o : Identification L (Base.rings K R E) O) (ho : (O : Set Y).Nonempty) :
    letI := local_of_cover c cover
    letI := productDomain red E
    ClosedDiagonal c → (∀ i, Product.HasMap X o (T i)) →
    ∃ α : Action X L, (∀ β : Action X L, β = α) ∧ P Y L O o α ∧
      ∀ i, letI := Product.chartDomain (T i) A
        ∃! F : RingedMap L (Product.source (T i) A),
          F.Agrees o (Product.intoField (T i) A) (Product.rational X E) ∧
            ∀ p g, F.pt (Product.over p g) = α.move g ((c i).pt p) := by
  let := local_of_cover c cover
  let := productDomain red E
  intro sep hm
  have he := fun i => Product.of_map o (representatives c cover) (hm i)
  obtain ⟨α, hu, hp⟩ := h Y ι L T c cover O o ho sep he
  refine ⟨α, hu, hp, fun i => ?_⟩
  let := Product.chartDomain (T i) A
  obtain ⟨F, hF, hf⟩ := Product.unique_map o sep cover ho i (he i)
  exact ⟨F, ⟨hF, α.specializes o sep cover i hF⟩, fun F' h' => hf F' h'.1⟩

end
end Char2Atlas
