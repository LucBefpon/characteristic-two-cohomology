import CharTwo.StrongFamilyInput
import CharTwo.StrongSpecializations
import CharTwo.SymbolBiOrderPositiveTotal

/-!
# Gorensteinness and strong F-regularity of the extended Tate family

The filtration by j+2m on the Laurent summand of exponent j and
height m has polynomial associated graded. The shift of the leading
term is essential here. The graded degree on a section of weight λ
is 2h(λ)−d(λ).
-/
namespace CharTwo.AffineGroup.Flag.Data
noncomputable section
open Vertex
set_option autoImplicit false
set_option maxHeartbeats 750000
variable {K A : Type} [Field K] [CommRing A] [Algebra K A]
  {G : AffineGroup K A} {F : G.Flag} (d : F.Data)

open FRegular
variable [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] (red : G.Reductive)


def positiveComparison : Transfer.Height K (d.positiveFamily red) d.familyPart where
  equiv := (d.positiveEquiv red).symm
  bottom := d.positiveFamily_negative red (by decide)
  grade m p := by
    have he := d.positiveEquiv_grade red m ((d.positiveEquiv red).symm p)
    rw [AlgEquiv.apply_symm_apply] at he
    exact he

include d red in
theorem family_singularities : Singularities G.tateRees := by
  let := Reductive.finite_tateRees (G := G)
  exact d.singularities_of_family red (d.positiveComparison red)

local instance : CommRing G.relativeComplex.H := Reductive.relativeRing G.relativeComplex

include d red in
theorem relative_singularities : Singularities G.relativeComplex.H :=
  Singularities.of_equiv red.relativeComparison.toRingEquiv (d.family_singularities red)

end
end CharTwo.AffineGroup.Flag.Data

#print axioms CharTwo.AffineGroup.Flag.Data.positiveComparison
#print axioms CharTwo.AffineGroup.Flag.Data.family_singularities
#print axioms CharTwo.AffineGroup.Flag.Data.relative_singularities
