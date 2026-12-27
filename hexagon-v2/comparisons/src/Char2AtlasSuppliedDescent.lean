import Char2AtlasAssembly

/-!
Uniform descent from the actual release Splitting predicate to independent
sheaves. The product input uses morphisms of the associated Zariski sheaves.
-/
namespace Char2Atlas.GivenSheaf
open TopologicalSpace CharTwo CharTwo.AffineGroup
open PhaseTwo.ManuscriptEmbedding (Extension RationalCanonical)
open PhaseTwo.ManuscriptEmbedding.Atlas (Splitting)
noncomputable section
set_option autoImplicit false

variable {K R A : Type} [Field K] [CommRing A] [Algebra K A] [CommRing R] [Algebra K R]
    {G : AffineGroup K A} {X : G.AlgebraAction R} {F : G.Flag} {d : F.Data}
    {C : R →+ R} [CharP K 2] [Algebra.FiniteType K A]

def All (red : G.Reductive) (d : F.Data) (X : G.AlgebraAction R) (C : R →+ R) : Prop :=
  ∀ (E : Type) [Field E] [Algebra K E] [Algebra R E] [IsScalarTower K R E] [IsFractionRing R E],
    ∃ D : E →+ E, Extension C D ∧ RationalCanonical d X D ∧
    ∃ τ : Operator (Base.rings K R E) 1, (Base.action X E).Canonical d τ ∧
      (∀ U (s : Sec (Base.rings K R E) U) (x : U), (τ.app U s).val x = D (s.val x)) ∧
      (∀ r, τ.app ⊤ (baseOn (Base.regular K R E) le_rfl r) =
        baseOn (Base.regular K R E) le_rfl (C r)) ∧
      ∀ (Y ι : Type) [TopologicalSpace Y] [PreirreducibleSpace Y]
        (P : GivenSheaf K E Y) (T : ι → Subalgebra K E) [∀ i, IsFractionRing (T i) E]
        [∀ i, Algebra.FiniteType K (T i)] [∀ i, IsIntegrallyClosed (T i)]
        (a : P.Cover T) (O : Opens Y) (o : P.Patch R O), (O : Set Y).Nonempty →
        letI := local_of_cover a.charts a.cover
        letI := productDomain red E
        ClosedDiagonal a.charts → (∀ i, Product.HasMap X o.identification (T i)) →
        ∃ α : Action X P.stalks, (∀ β : Action X P.stalks, β = α) ∧
          ∃ ψ : P.FMap, Result a o d α C D τ ψ ∧
            ∃ m : ∀ i, T i →+ T i, (∀ i, CharTwo.Vertex.FRegular.FLinear 1 (m i) ∧ m i 1 = 1) ∧
              Assembles a ψ m

theorem descent [IsAlgClosed K] (red : G.Reductive) (h : Splitting d X C) :
    All red d X C := by
  intro E _ _ _ _ _
  obtain ⟨D, he, hd, τ, hk, hv, hb, hg⟩ := simultaneous red h E
  refine ⟨D, he, hd, τ, hk, hv, hb, ?_⟩
  intro Y ι _ _ P T _ _ _ a O o ho
  let := local_of_cover a.charts a.cover
  let := productDomain red E
  intro sep hm
  obtain ⟨α, hu, ⟨σ, hc⟩, _⟩ := hg.of_maps a.charts a.cover o.identification ho sep hm
  have hr := a.result o ho hc
  exact ⟨α, hu, a.transfer σ, hr, hr.from_release he h ho sep hm⟩

end
end Char2Atlas.GivenSheaf
