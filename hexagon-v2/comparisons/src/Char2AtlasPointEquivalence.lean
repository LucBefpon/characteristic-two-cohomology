import Char2AtlasClosedPoints
import Char2AtlasCommonOpen

/-!
On an invariant common open the product-map hypothesis can be stated
entirely in terms of the underlying images of ordinary closed points.
-/
namespace Char2Atlas.Product
open TopologicalSpace CharTwo CharTwo.AffineGroup
open scoped TensorProduct
noncomputable section
set_option autoImplicit false

variable {K E R Y ι A : Type} [Field K] [Field E] [Algebra K E]
    [CommRing R] [Algebra K R] [Algebra R E] [IsScalarTower K R E] [IsFractionRing R E]
    [TopologicalSpace Y] [PreirreducibleSpace Y]
    {L : Y → Subalgebra K E} {O : Opens Y} {T : ι → Subalgebra K E} {B : Subalgebra K E}
    (o : Identification L (Base.rings K R E) O) (ho : (O : Set Y).Nonempty)
    [CommRing A] [Algebra K A] {G : AffineGroup K A} {X : G.AlgebraAction R}
    [IsAlgClosed K] [∀ y, IsLocalRing (L y)]
    [IsDomain (E ⊗[K] A)] [Algebra.FiniteType K A] [CharP K 2]

def OnClosed (X : G.AlgebraAction R) (o : Identification L (Base.rings K R E) O)
    (c : Affine L B) : Prop :=
  letI := chartDomain B A
  ∃ f : RingedMap L (source B A), Matches X o c f

include ho in
theorem hasMap_of_points [Algebra.FiniteType K B] [IsFractionRing B E]
    (red : G.Reductive) (c : Affine L B) (h : OnClosed X o c) : HasMap X o B := by
  let := chartDomain B A
  obtain ⟨f, hf⟩ := h
  exact ⟨f, agreement_of_closed_points o ho c f red hf⟩

include ho in
theorem pointwise_iff [∀ i, Algebra.FiniteType K (T i)] [∀ i, IsFractionRing (T i) E]
    (red : G.Reductive) {c : ∀ i, Affine L (T i)} (sep : ClosedDiagonal c)
    (cover : ∀ y, ∃ i, y ∈ (c i).domain)
    (hs : (Base.action X E).Invariant ⊤ (Set.range o.pt)) :
    (∀ i, OnClosed X o (c i)) ↔ (∀ i, HasMap X o (T i)) := by
  refine ⟨fun h i => hasMap_of_points o ho red _ (h i), ?_⟩
  intro h
  have he := fun i => of_map o (representatives c cover) (h i)
  obtain ⟨α⟩ := action_of_product sep cover he
  let W : Opens (PrimeSpectrum R) := ⟨Set.range o.pt, o.emb.isOpen_range⟩
  have ha := o.equivariant α (Base.action X E) sep cover (W := W) rfl hs
  intro i
  let := chartDomain (T i) A
  obtain ⟨f, hf⟩ := h i
  refine ⟨f, fun p _ hp g => ?_⟩
  obtain ⟨y, hy, hm⟩ := ha g ⟨_, hp⟩
  have eq := (α.specializes o sep cover i hf p g).trans hy
  refine ⟨eq.symm ▸ y.property, ?_⟩
  exact (congrArg o.pt (Subtype.ext eq)).trans hm

end
end Char2Atlas.Product
