import CharTwo.DerivedProperties
import CharTwo.SequenceSymbols
import CharTwo.DescentReductive
import CharTwo.BaseNaturality

/-!
# Evaluation and symbols for actual self-Ext

The assertion below quantifies over arbitrary characteristic-two
fields and all homomorphisms between connected reductive groups.
The map data have only the three representative formulas as constraints.
The remaining assertions apply to every such triple of equivalences.
-/
namespace CharTwo
noncomputable section
set_option autoImplicit false
open AffineGroup
open scoped TensorProduct

namespace AffineGroup

variable {K A : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
    {G : AffineGroup K A}

structure EvaluationAndSymbols (G : AffineGroup K A) (s : G.Smooth) : Prop where
  models : G.FirstModels
  maps : ∃! _ : G.DerivedMaps s, True
  properties : ∀ e : G.DerivedMaps s, e.Properties
  filtration : G.OrderFiltration
  extensions : G.SequenceSymbols s
  actions : G.ConjugationActions
  cohomology_ring : NormalGorensteinDomain K G.FirstExt
  tate_ring : NormalGorensteinDomain K G.T

theorem Reductive.evaluation_and_symbols (h : G.Reductive) :
    G.EvaluationAndSymbols h.smooth :=
  ⟨G.firstModels,h.unique_maps,h.properties,h.orderFiltration,h.sequenceSymbols,
    G.conjugationActions h.smooth,h.ext_ring.localized,
    ((theoremAFields K).at_group G h).tate_ring.localized⟩

/-- Alternative group test over a single algebraic closure. Smoothness
is a conclusion. -/
theorem MatrixCriterion.evaluation_and_symbols {L : Type} [Field L] [Algebra K L]
    [Algebra.IsAlgebraic K L] [IsAlgClosed L] (m : G.MatrixCriterion L) :
    ∃ s : G.Smooth, G.EvaluationAndSymbols s :=
  ⟨_,((G.reductive_iff_one_closure L).mpr m).evaluation_and_symbols⟩

end AffineGroup

/-- The comparison for all groups, fields and morphisms. -/
structure TheoremAOnExt : Prop where
  comparison : ∀ (K : Type) [Field K] [CharP K 2] {A : Type} [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] (G : AffineGroup K A) (h : G.Reductive), G.EvaluationAndSymbols h.smooth
  natural : ∀ (K : Type) [Field K] [CharP K 2] {A B : Type} [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] [CommRing B] [Algebra K B] [Algebra.FiniteType K B]
    {G : AffineGroup K A} {J : AffineGroup K B} (h : G.Reductive) (k : J.Reductive) (f : G.Hom J)
    (e : G.DerivedMaps h.smooth) (d : J.DerivedMaps k.smooth), DerivedNatural f e d
  geometric : ∀ (K L : Type) [Field K] [CharP K 2] [Field L] [Algebra K L]
    [Algebra.IsAlgebraic K L] [IsAlgClosed L] {A : Type} [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] (G : AffineGroup K A), G.MatrixCriterion L →
    ∃ s : G.Smooth, G.EvaluationAndSymbols s

theorem theoremAOnExt : TheoremAOnExt where
  comparison _ _ _ _ _ _ _ _ h := h.evaluation_and_symbols
  natural := by
    intro K _ _ A B _ _ _ _ _ _ G J h k f e d
    exact derivedNatural h k f e d
  geometric := by
    intro K L _ _ _ _ _ _ A _ _ _ G h
    exact h.evaluation_and_symbols

end
end CharTwo

#print axioms CharTwo.AffineGroup.Reductive.evaluation_and_symbols
#print axioms CharTwo.theoremAOnExt
