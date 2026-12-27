import CharTwo.FieldsComparison
import CharTwo.ManuscriptB
import CharTwo.SymbolCanonicalTotal

/-!
# Evaluation and symbols, weights and degrees

Joint result for Theorems A and B and the corollary on other ground
fields. The two versions use normalized cochains and derived
endomorphisms respectively. The latter include comparisons with
Yoneda sequences and their actual splicing operation. All choices of
root data used by B exist. The general field assertion concerns A.
-/
namespace CharTwo
open AffineGroup
set_option autoImplicit false

/-- The canonical isomorphisms use the direct sums of the graded
duals of local cohomology. Their generator has degree D in the
original grading. -/
structure GradedConsequences : Prop where
  all_flags : ∀ (K : Type) [Field K] [CharP K 2] [IsAlgClosed K]
    {A : Type} [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
    (G : AffineGroup K A) (h : G.Reductive) (F : G.Flag) (d : F.Data),
    d.SchemeTheoremB h ∧ G.cupAction_graded.ModuleShift G.cupInternal d.D d.D ∧
      G.extAction_graded.ModuleShift G.extInternal d.D d.D

theorem gradedConsequences : GradedConsequences where
  all_flags := by
    intro K _ _ _ A _ _ _ G h F d
    exact ⟨d.schemeTheoremB h,d.cup_module_shift h,d.derived_module_shift h⟩

/-- The two main theorems and the field corollary, with model comparisons. -/
structure Manuscript : Prop where
  normalized : RootDataExistence ∧ TheoremA ∧ TheoremB ∧ TheoremAFields
  evaluation : TheoremAOnExt
  weights : TheoremBOnExt
  graded : GradedConsequences
  scalar : ScalarCompatibility

theorem manuscript : Manuscript :=
  ⟨verifiedWithFields,theoremAOnExt,theoremBOnExt,gradedConsequences,scalarCompatibility⟩

end CharTwo

#print axioms CharTwo.gradedConsequences
#print axioms CharTwo.manuscript

