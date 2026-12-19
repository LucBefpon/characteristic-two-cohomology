import CharTwo.VertexOrbitCascade
import CharTwo.VertexOrbitInvariantRing
import CharTwo.SymbolPairInputs

/-!
# The orbit theorem

This is the two-row comparison of orbits.tex, lines 1–58. It applies to
every flag and every compatible choice of the rank-one parameters of the
cascade. It also accepts the original input of a torus and a Borel as
closed subgroup schemes. The dimension, density, images and grading
statements use the actual comparison maps, in both models of cohomology.
-/
namespace CharTwo
open AffineGroup
noncomputable section
set_option autoImplicit false

namespace AffineGroup.Flag.Data
open AlgebraAction
variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K] [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] {G : AffineGroup K A} {F : G.Flag} {d : F.Data}
    {red : G.Reductive} {n : G.Point K} {hn : n^2 = 1} {x : G.lie} {hx : G.rsq x = 0}
    (h : d.OrbitOnExt red n hn x hx)
include h

/-- The two dimensions, together with the dimensions of the two
source algebras and both right invariant rings. -/
theorem OrbitOnExt.dimensions :
    ringKrullDim G.Involutions = d.D ∧ ringKrullDim G.Cone = d.D ∧
    ringKrullDim G.T = d.D ∧ ringKrullDim G.FirstExt = d.D ∧
    ringKrullDim ↥((G.involutionAction red.smooth).reducedRight (involutionEval n hn)) = d.D ∧
    ringKrullDim ↥((G.coneAction red.smooth).reducedRight (coneEval x hx)) = d.D :=
  ⟨h.group.dimension,h.lie.dimension,h.group.source_dimension red.smooth,
    h.lie.source_dimension red.smooth,h.group.right_dimension,h.lie.right_dimension⟩

/-- An equality of subspaces characterized solely by scheme conditions
on the functions in K[G]. -/
theorem OrbitOnExt.graded_image (q : ℕ) :
    ((G.FirstExtq q).map ((G.coneAction red.smooth).pullOrbit
      (coneEval x hx) red.extEvaluation.toAlgHom).toLinearMap : Set A) =
      squareSet ((G.coneAction red.smooth).reducedRight (coneEval x hx)) ∩
      {a | d.SchemeEtaDegree q a} :=
  Set.ext fun a => h.degree_test q a

end AffineGroup.Flag.Data

/-- The orbit theorem with nonvacuity, arbitrary flags and independent
scheme-theoretic torus and positive Borel input. -/
structure TheoremOrbit : Prop where
  existence : RootDataExistence
  at_flag : ∀ (K : Type) [Field K] [CharP K 2] [IsAlgClosed K] {A : Type}
    [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
    (G : AffineGroup K A) (red : G.Reductive) (F : G.Flag) (d : F.Data),
    d.IndexConventions red ∧ d.Orbits red
  at_pair : ∀ (K : Type) [Field K] [CharP K 2] [IsAlgClosed K] {A : Type}
    [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
    (G : AffineGroup K A) (h : G.SchemeCriterion),
    let red := G.reductive_iff_scheme.mpr h
    (∃ r, Nonempty (G.SchemePairs r)) ∧
    ∀ {r : ℕ} (p : G.SchemePairs r),
      (p.flag red).T.splitMap = p.val.1 ∧ (p.flag red).plus = p.val.2.points K ∧
      Nonempty (p.flag red).Data ∧
      ∀ d : (p.flag red).Data, d.IndexConventions red ∧ d.Orbits red

theorem theoremOrbit : TheoremOrbit where
  existence := root_data_existence
  at_flag := by
    intro K _ _ _ A _ _ _ G red F d
    exact ⟨d.index_conventions red,d.orbits red⟩
  at_pair := by
    intro K _ _ _ A _ _ _ G h
    let red := G.reductive_iff_scheme.mpr h
    exact ⟨G.scheme_pair_exists red,fun {_} p =>
      ⟨p.flag_torus red,rfl,p.has_data red,fun d => ⟨d.index_conventions red,d.orbits red⟩⟩⟩

end
end CharTwo

#print axioms CharTwo.AffineGroup.AlgebraAction.OrbitRow.chain
#print axioms CharTwo.AffineGroup.AlgebraAction.OrbitRow.squareRoot_sq
#print axioms CharTwo.AffineGroup.Flag.Data.CascadeParameters.orbit
#print axioms CharTwo.AffineGroup.Flag.Data.OrbitAt.degree_test
#print axioms CharTwo.AffineGroup.Flag.Data.OrbitOnExt.dimensions
#print axioms CharTwo.AffineGroup.Flag.Data.OrbitOnExt.graded_image
#print axioms CharTwo.theoremOrbit
