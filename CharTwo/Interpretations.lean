import CharTwo.SchemeEvaluation
import CharTwo.SchemeDegrees
import CharTwo.SymbolSchemePairs
import CharTwo.SymbolAdjunction

/-!
# Combined statements and their concrete interpretations

The original theorems and the field corollary are in `manuscript`.
This endpoint gives further presentations using arbitrary represented
group functors, arbitrary rational resolutions, scheme-theoretic choices
of a torus and Borel, inverse scalar change, and formal power series.
-/
namespace CharTwo
noncomputable section
set_option autoImplicit false
open AffineGroup
open scoped TensorProduct

structure RepresentedStatements : Prop where
  group : ∀ (K : Type) [Field K] [CharP K 2] {A : Type} [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] (F : GroupFunctor K) (P : F.Coordinates A) (h : F.Reductive),
    (∃! G : AffineGroup K A, P.Realizes G) ∧
      P.groupScheme.EvaluationAndSymbols (P.red h).smooth
  natural : ∀ (K : Type) [Field K] [CharP K 2] {A B : Type} [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] [CommRing B] [Algebra K B] [Algebra.FiniteType K B]
    {F H : GroupFunctor K} (P : F.Coordinates A) (Q : H.Coordinates B)
    (h : F.Reductive) (k : H.Reductive) (v : F.Hom H)
    (e : P.groupScheme.DerivedMaps (P.red h).smooth)
    (d : Q.groupScheme.DerivedMaps (Q.red k).smooth),
    (P.red h).comparisonActions.Natural (Q.red k).comparisonActions (P.homEquiv Q v) e d
  change : ∀ (K : Type) [Field K] [CharP K 2] {A B : Type} [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] [CommRing B] [Algebra K B] [Algebra.FiniteType K B]
    {F : GroupFunctor K} (P : F.Coordinates A) (U : F.Coordinates B) (h : F.Reductive)
    (e : P.groupScheme.DerivedMaps (P.red h).smooth)
    (d : U.groupScheme.DerivedMaps (U.red h).smooth), (P.change U).Change e d
  weights : ∀ (K : Type) [Field K] [CharP K 2] [IsAlgClosed K] {A : Type} [CommRing A]
    [Algebra K A] [Algebra.FiniteType K A] (F : GroupFunctor K) (P : F.Coordinates A)
    (h : F.Reductive),
    (∃ r, Nonempty (P.groupScheme.SchemePairs r)) ∧
      ∀ {r : ℕ} (f : P.groupScheme.SplitMap r) (hf : f.ClosedImmersion) (hm : f.Maximal)
        (U : P.groupScheme.SubgroupEquations) (hu : U.SchemeBorel), f.InSubgroup U →
          f.WeightsAt (P.red h) hf hm hu

theorem representedStatements : RepresentedStatements where
  group := by
    intro K _ _ A _ _ _ F P h
    exact ⟨P.unique,P.theoremA h⟩
  natural := by
    intro K _ _ A B _ _ _ _ _ _ F H P Q h k v e d
    exact P.theoremA_natural Q h k v e d
  change := by
    intro K _ _ A B _ _ _ _ _ _ F P U h e d
    exact P.theoremA_change U h e d
  weights := by
    intro K _ _ _ A _ _ _ F P h
    exact theoremBOnSchemePairs K P.groupScheme (P.groupScheme.reductive_iff_scheme.mp (P.red h))

/-- The opposite-Borel character induces precisely the summand used
in the character identity. Its section product is the Cartan product. -/
def InducedSections : Prop :=
  ∀ (K : Type) [Field K] [CharP K 2] [IsAlgClosed K] {A : Type} [CommRing A]
    [Algebra K A] [Algebra.FiniteType K A] (G : AffineGroup K A) (h : G.Reductive)
    (F : G.Flag) (d : F.Data),
    (∀ a : F.P, (Hull.incl F.minus).ExtendsCharacter F.T.splitMap a (d.lowerCharacter h a) ∧
      d.RationalInduction h a (Hull.incl F.minus) (d.lowerCharacter h a)) ∧
    ∀ (i k : d.Λ) (x : d.nabla i.val) (y : d.nabla k.val),
      d.cartanFamily.incl (i+k) ((d.cartanPair h i.val k.val).val (x ⊗ₜ[K] y)) =
        d.cartanFamily.incl i x * d.cartanFamily.incl k y

theorem inducedSections : InducedSections := by
  intro K _ _ _ A _ _ _ G h F d
  exact ⟨d.induction_adjunction h,d.cartanPair_incl h⟩

structure VerifiedStatements : Prop where
  main : Manuscript
  schemes : TheoremAOnSchemes
  pairs : TheoremBOnSchemePairs
  series : FormalCharacters
  functors : RepresentedStatements
  sections : InducedSections

theorem verifiedStatements : VerifiedStatements :=
  ⟨manuscript,theoremAOnSchemes,theoremBOnSchemePairs,formalCharacters,representedStatements,inducedSections⟩

end
end CharTwo

#print axioms CharTwo.representedStatements
#print axioms CharTwo.inducedSections
#print axioms CharTwo.verifiedStatements
