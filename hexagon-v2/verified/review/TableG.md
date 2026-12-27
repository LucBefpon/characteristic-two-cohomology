# The G₂ example and table after Corollary 9.3

TeX lines 2630–2657 are the reference for this review. The main Lean
statement is [`PhaseTwo.ManuscriptTable.GTwo.typeG2_table`](../client/PhaseTwo/ManuscriptTableG2.lean#L95).
The base is algebraically closed of characteristic two. The group has
finite type coordinate algebra, is [semisimple](../src/PhaseTwo/DerivedCoverSemisimpleDef.lean#L19)
and carries a flag with [Cartan data](../src/CharTwo/DegreeTableBridge.lean#L32)
of [type G₂](../src/CharTwo/DegreeTableG2.lean#L75). The simple-root
indices 0 and 1 are the short root α and the long root β. The
[fundamental weights](../client/PhaseTwo/ManuscriptLateClassicalG2Source.lean#L21)
are constructed in the actual character lattice. No choice of a matrix
realization or further simply connected hypothesis is needed.

## The exchanged pairs and the obstruction

* [`positive`, `signed`, `negative`](../client/PhaseTwo/ManuscriptTableGRoots.lean#L129)
  give the six positive roots, their negatives and the action of the
  longest element. [`long_label`, `short_label`](../client/PhaseTwo/ManuscriptTableGReflections.lean#L67)
  identify the two actions as reflections in θ = 3α + 2β and 2α + β.
* [`short_pair`, `long_pair`](../client/PhaseTwo/ManuscriptTableGBrackets.lean#L47)
  verify both directions of each exchange and the respective sums β
  and α. [`coefficients`, `strings`](../client/PhaseTwo/ManuscriptTableGBrackets.lean#L37)
  give the magnitudes 1 and 2 under the root-string convention and
  verify the backward strings in the group's signed roots.
  [`short_bracket`](../client/PhaseTwo/ManuscriptTableGBrackets.lean#L77)
  and [`long_bracket`](../client/PhaseTwo/ManuscriptTableGBrackets.lean#L106)
  separately prove nonvanishing and vanishing in the actual Lie algebra
  for any compatible root groups. The integer two refers to the
  Chevalley coefficient before reduction.
* [`short_omega`](../client/PhaseTwo/ManuscriptTableGOmega.lean#L93)
  gives precisely {β, −β}. [`missing`, `short_not_open`](../client/PhaseTwo/ManuscriptTableGDense.lean#L73)
  exclude the proposed singleton index {β} on both sides of the
  orbit correspondence and rule out openness for every involutive
  normalizer lift of that reflection.

## The entries and their geometric meaning

| Action | p | r | a | Size of Ω | Dimension | Differential rank | Generators |
|---|---:|---:|---:|---:|---:|---:|---|
| [Long](../client/PhaseTwo/ManuscriptTableGRows.lean#L51) | 5 | 1 | 1 | 0 | 6 | 6 | ω₂ |
| [Short](../client/PhaseTwo/ManuscriptTableGRows.lean#L71) | 5 | 1 | 1 | 2 | 8 | 6 | ω₁, ω₂ |
| [Longest](../client/PhaseTwo/ManuscriptTableGRows.lean#L97) | 6 | 2 | 0 | 0 | 8 | 6 | ω₁, ω₂ |

[`Entry`](../client/PhaseTwo/ManuscriptTableGRows.lean#L39) records
the initial index, deletion of the positive obstruction roots,
the numerical invariants, and equality of the surviving monoid with
the [additive closure of the displayed weights](../client/PhaseTwo/ManuscriptTableGFaces.lean#L72).
The [shared row theorem](../client/PhaseTwo/ManuscriptTableSpRow.lean#L35)
constructs an involutive lift and gives its group orbit conclusion for
every lift. It produces a moving Levi, compatible flag and nonempty
cascade data, with the Lie conclusion for every such cascade. The
dimensions are Krull dimensions of actual orbit closure rings. The
ranks are dimensions of the images of the two orbit differentials.
[`Entry.geometry`, `Entry.D_y`, `ranks`](../client/PhaseTwo/ManuscriptTableGOperators.lean#L41)
also give rank 6 for the operators 1 − Ad(y) and ad(x) themselves
in all three rows. The first of these statements allows arbitrary
paired points with exponential conjugate to the chosen lift.

[`explicit`](../client/PhaseTwo/ManuscriptTableGActual.lean#L64)
exhibits the two rank-one representatives and the product over the
[computed cascade](../client/PhaseTwo/ManuscriptTableGActual.lean#L39)
{θ, α}. For the two reflections
[`root_match`](../client/PhaseTwo/ManuscriptTableGCascade.lean#L67)
identifies the moving Levi's single cascade root. The three Lie
representatives are respectively \(E_{-θ}\), \(E_{-(2α+β)}\) and
\(E_{-θ}+E_{-α}\). Their exponentials are conjugate to the respective
group lifts. Compatible root groups exist by
[`root_structure`](../src/CharTwo/FlagComparison.lean#L18) and
[`spaces`](../src/CharTwo/SymbolRankOneGauss.lean#L74).

[`same_dense`](../client/PhaseTwo/ManuscriptTableGDense.lean#L93)
proves conjugacy of arbitrary lifts of the short reflection and the
longest element, vanishing of both orbit ideals for both representatives,
and conjugacy of their paired Lie points. [`Entry.topological`](../client/PhaseTwo/ManuscriptTableGSpectrum.lean#L41)
gives density of both rational orbits in the respective prime spectra.

## Exhaustion and the unique maximum of length

[`Weyl.catalogue`](../client/PhaseTwo/ManuscriptTableGMatrices.lean#L135)
bounds the possible actions by testing the images of α, β, α + β and θ.
[`Weyl.exhaustive`](../client/PhaseTwo/ManuscriptTableGExhaust.lean#L114)
treats every involutive lattice automorphism preserving the signed
roots and the metric. The [conjugators](../client/PhaseTwo/ManuscriptTableSpConj.lean#L20)
belong to the reflection monoid. [`different`, `group_cases`](../client/PhaseTwo/ManuscriptTableG2.lean#L42)
separate the three nonidentity Weyl classes and cover the actual
nonidentity group involutions using any chosen lifts.
[`distinct`, `tr_iff`, `lie_cases`](../client/PhaseTwo/ManuscriptTableGClasses.lean#L38)
prove that there are two geometric classes, distinguished by dimension,
and give the corresponding classification of the nonzero nullcone points.

[`Weyl.Length`](../client/PhaseTwo/ManuscriptTableGLongest.lean#L43)
means minimal word length in the two actual simple reflections.
[`unique_longest`](../client/PhaseTwo/ManuscriptTableGLongest.lean#L116)
proves that the short reflection has length 5 and every other conjugate
has length 1 or 3. The lower bound is by induction on arbitrary words.

## Parenthetical reference at lines 2631–2632

[`SemisimpleClass.short_class`](../client/PhaseTwo/ManuscriptTableGSemisimple.lean#L95)
independently proves the mathematical identification. A
[nonidentity point of the maximal torus killed by three](../client/PhaseTwo/ManuscriptTableGOrderThree.lean#L54)
has a [conjugate in this very cell](../client/PhaseTwo/ManuscriptTableGOrderThree.lean#L87).
Using the [toral and long-root directions](../client/PhaseTwo/ManuscriptTableGMove.lean#L42)
and [two nonzero brackets](../client/PhaseTwo/ManuscriptTableGSpan.lean#L41)
gives [all tangent directions and density](../client/PhaseTwo/ManuscriptTableGSemisimpleDense.lean#L63).
A [principal lifting chart](../client/PhaseTwo/ManuscriptTableGChart.lean#L45)
gives the [open Borel orbit](../client/PhaseTwo/ManuscriptTableGOpen.lean#L82).
The short reflection is the [unique label](../client/PhaseTwo/ManuscriptTableGSemisimple.lean#L82)
both by the open-orbit criterion and by
[dense intersection](../client/PhaseTwo/ManuscriptTableGSemisimple.lean#L46)
with a Borel double coset. The latter tests vanishing of regular functions
on the ambient group. No bibliographic claim about the contents or
numbering of an external table is kernel-checked.
