import CharTwo.PerpComparison
import CharTwo.VertexTorusStructure
import CharTwo.FlagCoroot

/-!
# Comparison for every flag and every choice of root data

The maximal torus supplies the zero weight space. Extremal projective
orbits supply the signed root space bound and exclude doubles.
The remaining structure choices are only needed for the existence
assertion and for applying the result to a group with no given flag.
-/
namespace CharTwo
open AffineGroup AffineGroup.Flag
noncomputable section
set_option autoImplicit false

theorem root_structure : RootStructure := by
  intro K _ _ _ A _ _ _ G red F d
  exact d.root_criterion red (F.T.self_of_maximal red F.maximal)

theorem AffineGroup.Flag.Data.both {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K]
    [CommRing A] [Algebra K A] [Algebra.FiniteType K A] {G : AffineGroup K A}
    {F : G.Flag} (d : F.Data) (red : G.Reductive) :
    G.TheoremAAt red.smooth ∧ d.TheoremBAt red.smooth := by
  obtain ⟨rank,hr⟩ := root_structure K G red F d
  exact rank.both red hr

theorem theoremB : TheoremB := by
  intro K _ _ _ A _ _ _ G red F d
  exact (d.both red).2

theorem theoremA_of_choices (choices : RootDataExistence) : TheoremA :=
  (joint_of_structure choices root_structure).1

end
end CharTwo

#print axioms CharTwo.root_structure
#print axioms CharTwo.AffineGroup.Flag.Data.both
#print axioms CharTwo.theoremB
#print axioms CharTwo.theoremA_of_choices
