import CharTwo.BarJacobsonFraction

/-!
# The field degree of infinitesimal invariants

This supplies the alternative derivation of the middle degree in
`inputs/source/orbits.tex`, Proposition `prop:degrees`, up to the rank of
the geometric action. It makes no smoothness assumption, requires no
perfectness and allows an infinite family of derivations.

* `BarJacobsonBasic` proves closure of the entire span under the Leibniz rule,
  squares and commutators from the corresponding generator conditions.
* `BarJacobsonDual` chooses field elements whose evaluations form a dual
  basis of the operator space. The normalized derivations evaluate to the
  identity matrix on those elements.
* `BarJacobsonSplit` proves a two-term linear equivalence at each step of
  adjoining a variable to the common kernel. The argument includes the
  zero-rank case and proves finite dimensionality.
* `BarJacobsonDegree` combines these results. Closure forces all squares and
  commutators of normalized derivations to vanish. `Jacobson.degree` and
  `Jacobson.degree_range` compute the field degree as two to the rank.
* `BarJacobsonClear` proves the square-denominator formulas.
  `BarJacobsonExtend` constructs the unique extensions and transports both
  operator identities.
* `BarJacobsonConstants` identifies the field of constants as a fraction
  field by `Jacobson.constants_isFractionRing` and as the image of the
  natural inclusion by `Jacobson.fieldRange_incl`.
* `BarJacobsonFraction` derives the degree over a subalgebra of constants
  or a presentation by an injective ring map, with canonical or prescribed
  maps of fraction fields. Its principal endpoints are
  `Jacobson.fraction_degree` and `Jacobson.subalgebra_degree`.

For a geometric application the ring of constants, the restricted
derivation identities and the finite rank of the span must be identified.
This generic argument does not assert that the scheme stabilizer is smooth
or that the map of homogeneous spaces is finite locally free.
-/
