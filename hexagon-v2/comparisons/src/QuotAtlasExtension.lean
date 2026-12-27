import QuotAtlasIntertwine
import QuotAtlasEmbeddings

/-! Application of the proved target theorem to an actual RingedMap.
The extension is unique even among all Frobenius-linear maps agreeing
under pullback, without a canonicity condition on the competitor. -/
namespace QuotAtlas
open TopologicalSpace Char2Atlas CharTwo CharTwo.AffineGroup CharTwo.OrbitOpen
open scoped TensorProduct
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 160000

variable {K A R Q E Y ι : Type} [Field K] [CommRing A] [Algebra K A]
    [CommRing R] [Algebra K R] [CharP K 2] [Algebra.FiniteType K A]
    [Field Q] [Algebra K Q] [Algebra R Q] [IsScalarTower K R Q] [IsFractionRing R Q]
    [Field E] [Algebra K E] [TopologicalSpace Y] [PreirreducibleSpace Y]
    {G : AffineGroup K A} {red : G.Reductive} {B : G.Flag} {d : B.Data}
    {X : G.AlgebraAction R} {C : R →+ R} {j : R →ₐ[K] A} {H : Further X}
    {P : GivenSheaf K E Y} {T : ι → Subalgebra K E} [∀ i, IsFractionRing (T i) E]
    [∀ i, Algebra.FiniteType K (T i)] [∀ i, IsIntegrallyClosed (T i)]

theorem Embeddings.at_immersion (h : Embeddings red d X j C H)
    (σ : Operator (openRings K Q (charts j)) 1)
    (hσ : ∀ r, σ.app ⊤ (openCoord K Q (charts j) r) = openCoord K Q (charts j) (C r))
    (a : P.Cover T) (F : RingedMap P.stalks (openRings K Q (charts j)))
    (hf : Topology.IsOpenEmbedding F.pt) (hs : StalkIso F) :
    let O : Opens Y := ⟨Set.range F.pt,hf.isOpen_range⟩
    let w : O ≃ₜ zariski (charts j) := hf.isEmbedding.toHomeomorph.symm
    letI := local_of_cover a.charts a.cover
    letI := productDomain red E
    letI : ∀ i, IsDomain (T i ⊗[K] A) := fun i => Product.chartDomain (T i) A
    ClosedDiagonal a.charts → ∀ f : ∀ i, PrimeSpectrum (T i ⊗[K] A) → Y,
      (∀ i, P.HasPullback (Product.source (T i) A) (f i)) →
      (∀ i, OnClosed X a w i (f i)) →
      ∃ ψ : P.FMap, PullsOperator a F ψ σ ∧ (∀ ψ', PullsOperator a F ψ' σ → ψ' = ψ) ∧
        ∀ V (s : P.obj V), ψ.app V (s^2) = s := by
  intro O w
  let := local_of_cover a.charts a.cover
  let := productDomain red E
  let : ∀ i, IsDomain (T i ⊗[K] A) := fun i => Product.chartDomain (T i) A
  intro sep f hp hm
  obtain ⟨_,hu,all⟩ := h
  obtain ⟨c,he⟩ := coordinates_of_immersion a F hf hs hu
  let := (c.scalar hu).toRingHom.toAlgebra
  let := c.tower hu
  let := c.fraction a hu
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,ψ,_,_,hr,_⟩ := all E Y ι P T a O w c sep f hp hm
  have eq (ψ' : P.FMap) := pulls_iff a F hs (O := O) (Set.ext fun _ => Iff.rfl)
    (e := (c.targetPatch hu a).coord) (ψ := ψ') he hσ
  exact ⟨ψ,(eq ψ).mpr hr.base,fun ψ' h' => hr.unique ψ' ((eq ψ').mp h'),hr.retract⟩

#print axioms Embeddings.at_immersion

end
end QuotAtlas
