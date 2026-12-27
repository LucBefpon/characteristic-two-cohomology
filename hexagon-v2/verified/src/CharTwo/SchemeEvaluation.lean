import CharTwo.FunctorTheorems
import CharTwo.BarAlternate

/-!
# Evaluation and symbols under an intrinsic geometric subgroup test

Check the group over one algebraic closure by smoothness, absence of
nontrivial idempotents and triviality of the smooth connected normal
unipotent radical. Unipotence admits the fixed-vector criterion.

The maps over the original field are uniquely specified by formulas.
Naturality applies to every group homomorphism and all choices of the
maps and induced rational actions. Multiplication in cohomology may
be computed with an arbitrary rational injective resolution.
-/
namespace CharTwo
noncomputable section
set_option autoImplicit false
open AffineGroup Bar.Alternate
attribute [local instance] AffineGroup.finite_first AffineGroup.finite_dist

structure TheoremAOnSchemes : Prop where
  group : ∀ (K L : Type) [Field K] [CharP K 2] [Field L] [Algebra K L]
    [Algebra.IsAlgebraic K L] [IsAlgClosed L] {A : Type} [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] (G : AffineGroup K A), (G.extendField L).IntrinsicCriterion →
      ∃ s : G.Smooth, G.TheoremAAt s ∧ G.EvaluationAndSymbols s ∧
        (∃! _ : G.ComparisonActions s, True) ∧
        ∀ I : RationalTerms G.firstGroup, G.AlternateSelfExt I.model
  natural : ∀ (K L : Type) [Field K] [CharP K 2] [Field L] [Algebra K L]
    [Algebra.IsAlgebraic K L] [IsAlgClosed L] {A B : Type} [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] [CommRing B] [Algebra K B] [Algebra.FiniteType K B]
    {G : AffineGroup K A} {J : AffineGroup K B},
    (G.extendField L).IntrinsicCriterion → (J.extendField L).IntrinsicCriterion →
      ∀ (f : G.Hom J) {s : G.Smooth} {t : J.Smooth}
        (X : G.ComparisonActions s) (Y : J.ComparisonActions t)
        (e : G.DerivedMaps s) (d : J.DerivedMaps t),
        NaturalComparisons s t f ∧ X.Natural Y f e d

theorem theoremAOnSchemes : TheoremAOnSchemes where
  group := by
    intro K L _ _ _ _ _ _ A _ _ _ G g
    have h := (G.reductive_iff_intrinsic_closure L).mpr g
    exact ⟨h.smooth,(theoremAFields K).at_group G h,h.evaluation_and_symbols,
      ⟨h.comparisonActions,trivial,fun _ _ => Subsingleton.elim _ _⟩,G.allRationalResolutions⟩
  natural := by
    intro K L _ _ _ _ _ _ A B _ _ _ _ _ _ G J g j f s t X Y e d
    have h := (G.reductive_iff_intrinsic_closure L).mpr g
    have k := (J.reductive_iff_intrinsic_closure L).mpr j
    refine ⟨naturalComparisons s t f,?_⟩
    rw [Subsingleton.elim X h.comparisonActions,Subsingleton.elim Y k.comparisonActions]
    exact h.rational_natural k f e d

end
end CharTwo

#print axioms CharTwo.theoremAOnSchemes
