import CharTwo.SymbolSchemeProduct

/-!
# Theorem B and the choice of input subgroups

## Statement and coverage

Theorem B in the introduction fixes a maximal torus and a positive
Borel containing it, with unipotent radical U. The base at this step
is an algebraically closed field of characteristic two. The input to
`CharTwo.theoremBOnSchemePairs` uses the scheme criterion for connected
reductivity and takes precisely these two choices. The torus is given
in split coordinates of arbitrary rank. Its natural homomorphisms are
specified on every commutative test algebra. The Borel is given by an
ideal cutting out subgroups on all test algebras. A closed immersion
of affine groups can be used directly via
`SplitMap.scheme_weights_at_hom`. The original `Torus.WeightsAt`
conclusion is also available via `SplitMap.weights_at`.

No opposite Borel, weight bound, root data, smoothness of a reduced
Borel, uniform derived length, or restriction on the central isogeny
is supplied by the caller. The theorem gives a unique opposite
subgroup scheme, the exact sum of its ideal and the positive Borel
ideal, existence of the requisite root data, and for every such datum
the conclusions of `Flag.Data.WeightsAndDegrees` and the extra tests in
`Flag.Data.InputTests`. Those tests evaluate every weight on the original
torus maps, identify the invariants for any presentation of the
unipotent radical, and use the unique character on the full opposite
Borel extending a prescribed torus character. The latter test has the
inverse on the right translate, consistent with the convention on
induced sections. All point tests for these assertions allow nilpotents.

## Dependencies

* `SymbolSchemeLaurent` and `SymbolSchemeEmbedding` use
  `VertexSchemeTorusPoints` and `VertexSubgroupEquations` to identify
  closed embeddings by surjectivity of the Laurent pullback.
  `SymbolSchemeTorus` and `SymbolSchemeMaximal` recover both descriptions
  of a torus and compare containment and maximality in arbitrary ranks.
* `SymbolSchemeConnected` uses the idempotent test for connectedness,
  point separation for reduced groups, and the closed immersion API in
  `VertexClosedFunctor`. `SymbolSchemeCommutator` and
  `SymbolSchemeSolvable` compare each derived subgroup with the closure
  of its ground points via two generic points. A single derived length
  works over all test algebras.
* `SymbolSchemeBorel` and `SymbolSchemeEquations` prove the equivalences
  for Borels and their order, both in terms of morphisms and of ideals.
  `SymbolSchemeOpposite` uses `SymbolIndexFlags` and the torus projection
  in `SymbolIndexRetraction` to prove an ideal equality before taking
  radicals. `SymbolSchemeFlags` deduces uniqueness of the opposite on
  every test algebra.
* `SymbolSchemeTests` transports the tests of `VertexSchemeFlags`.
  `SymbolSchemeWeights` combines them with `VertexUpperRadical`,
  `VertexGeometricCriterion` and `ManuscriptB`. `SymbolSchemePairs`
  supplies the equivalence of input spaces, nonemptiness for every
  group, and the main theorem. `SymbolSchemeProduct` proves the
  factorization B = TU for the original maps on all algebras.
-/

open CharTwo CharTwo.AffineGroup

#print axioms SplitMap.closed_iff_surjective
#print axioms SplitMap.chartEquiv
#print axioms SplitMap.maximalEquiv
#print axioms SplitMap.ClosedImmersion.contained_iff
#print axioms schemeConnected_iff_ground
#print axioms SchemeConnected.smooth
#print axioms Hull.commutator_range
#print axioms schemeSolvable_iff_ground
#print axioms schemeSolvable_iff_pointwise
#print axioms Hom.contained_iff_factor
#print axioms Hom.schemeBorel_iff
#print axioms Hom.SchemeBorel.identified
#print axioms Hom.ClosedImmersion.schemeBorel_equations
#print axioms SubgroupEquations.schemeBorel_iff_ground
#print axioms borelEquiv
#print axioms pairEquiv
#print axioms Torus.half_ideal_sum
#print axioms SplitMap.opposite_ideal
#print axioms SplitMap.existsUnique_opposite
#print axioms SplitMap.radical_exists
#print axioms SplitMap.borel_product
#print axioms Flag.Data.input_tests
#print axioms SplitMap.weights_at
#print axioms SplitMap.scheme_weights_at
#print axioms SplitMap.scheme_weights_at_hom
#print axioms SplitMap.scheme_weights_at_equations
#print axioms scheme_pair_exists
#print axioms theoremBOnSchemePairs
