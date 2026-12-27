import CharTwo.SymbolSLReductive
import CharTwo.FunctorTheorems
import CharTwo.SymbolSchemePairs

/-!
# The universal theorems instantiated at SL₂

The coordinate algebra, finite type, geometric connectedness, smoothness,
and reductivity have all been constructed. The only parameters left are
the base field and (for the representation theorem) the chosen flag.
-/
namespace CharTwo.SL2
noncomputable section
set_option autoImplicit false
variable (K : Type) [Field K] [CharP K 2]

theorem theoremA : (group K).EvaluationAndSymbols (reductive K).smooth :=
  (coordinates K).theoremA (functor_reductive K)

variable [IsAlgClosed K]

theorem theoremB :
    Nonempty (group K).Flag ∧ ∀ F : (group K).Flag, Nonempty F.Data ∧
      ∀ d : F.Data, d.IndexConventions (reductive K) ∧ d.WeightsAndDegrees (reductive K) ∧
        (group K).extAction_graded.ModuleShift (group K).extInternal d.D d.D :=
  (coordinates K).all_choices (functor_reductive K)

theorem theoremB_scheme :
    (∃ r, Nonempty ((group K).SchemePairs r)) ∧
    ∀ {r : ℕ} (f : (group K).SplitMap r) (hf : f.ClosedImmersion) (hm : f.Maximal)
      (U : (group K).SubgroupEquations) (hu : U.SchemeBorel), f.InSubgroup U →
        f.WeightsAt (reductive K) hf hm hu :=
  theoremBOnSchemePairs K (group K) ((group K).reductive_iff_scheme.mp (reductive K))

end
end CharTwo.SL2
