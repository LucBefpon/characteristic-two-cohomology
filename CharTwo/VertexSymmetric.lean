import CharTwo.VertexSymmetricBasis
import CharTwo.VertexSymmetricMaps

/-!
# Symmetric algebra and initial form in Theorem A

For a finite-type affine group over a field of characteristic two,
`polynomial_universal` and `polynomialModel_D` identify the cochains
used by the proof. At a smooth identity, `initialIso_class` identifies
the specified map from the actual ideal quotient. The comparison below
is canonical between arbitrary realizations, and `mapsEquiv` compares
the exact data of the three maps in the theorem statement.

## Crosswalk to inputs/source/introduction.tex

* Lines 50–58. The map of generators is the actual
  `Restricted.linear` in `Nullcone`. Its freeness is
  `AffineGroup.polynomial_universal`. The grading uses products of
  covectors and equals `homogeneousSubmodule` by `polynomial_part`.
  `SymmetricModel.part_unique` forces this grading from the degree of
  the generators. The universal scaling test `part_iff_scaling` uses an
  indeterminate and so works even over the two-element field.
  `Cochains.D_existsUnique` proves uniqueness of the degree-one
  derivation from the square formula on the ground Lie algebra.
  `D_tensor` and `D_test_unique` give the law and uniqueness on all
  scalar extensions, including rings with nilpotents. The chain algebra
  constructed from any second Lie basis appears in `basisChain`.
  `fromExt` identifies its intrinsic counterpart with self-Ext using
  the existing multiplicative comparison.
* Lines 60–73. The Tate quotient and existence condition on a fixed
  representative are exactly `Symbol.cls`, `Symbol.mem_F` and
  `AffineGroup.orderAt_mem`. The convention at nonpositive orders
  is `orderAt_nonpos`, with zero quotient at strictly negative orders
  by `orderQuotient_negative`. The domain of `initialIso` is the quotient
  of the subspace m^q by the subspace m^(q+1) inside it.
  `initialIso_class` gives the image of the class of a regular function.
  At q = 1 the pairing with a tangent vector is evaluation of its
  derivation, by `cotangentIso_pair` and `initial_cotangent`.
  `initial_zero_iff` and `initial_eq_iff` concern orders of functions.
  After passage to cohomology, `orderSymbol_class` and
  `transfer_criterion` concern orders modulo transfers. Both literal
  quotient maps are rational on every test ring by
  `initialIso_rational` and `orderSymbol_rational`.
* Lines 75–78. `equations_linear` and `test_equations` identify the
  unreduced equations of the restricted square. `conePoints` identifies
  the reduction on reduced tests. `adjoint_point`, `cone_point` and
  `cone_invariants` cover conjugation and first-kernel fixed functions.
  The first-kernel test always includes nonreduced test rings.
* Lines 80–100. `mapsEquiv` is a two-sided equivalence with the exact
  three representative formulas of `DerivedMaps` before any rigidity
  or equivariance claim. `evaluation_and_symbols` and `natural` apply
  these formulas to every realization over the original field.
  `extensionSymbol_iff` also preserves the Yoneda sequence predicate.

## Direct dependencies

The first two columns use suffixes of `CharTwo.VertexSymmetric`.
Other inputs are modules of `CharTwo`.

| Module | Internal inputs | Other inputs |
| --- | --- | --- |
| Universal | | Nullcone |
| Base | Universal | |
| Grading | Base | |
| Polynomial | Universal | LocalBasisChange |
| Differential | Polynomial | LocalEquivalence |
| Tests | Differential | VertexMatrixConeBase, ConeAction |
| Cone | Differential | SymbolCohomology |
| ConeTests | Cone, Tests | |
| Adic | Cone | |
| Quotient | Adic | |
| Cotangent | Quotient | |
| Initial | Cotangent | |
| Natural | ConeTests, Initial | SymbolNaturality |
| Pieces | Grading, Natural | ConeGrading |
| Basis | Pieces | |
| Adjoint | Pieces | DerivedAction, ActionPullback |
| Cup | Adjoint | |
| Derived | Cup | DerivedProperties |
| Rational | Derived | |
| Maps | Rational | |
| This module | Basis, Maps | |

The symmetric algebra, differential, adic and test-point comparisons
are independent of the proof of Theorem A. The applications to the
three derived maps use the established theorem through
`DerivedProperties`. No density, perfection or algebraic closedness
hypothesis is added.
-/

namespace CharTwo.AffineGroup.Cochains
open Symbol Frontier.Tate
noncomputable section
set_option autoImplicit false

variable {K A R S : Type} [Field K] [CharP K 2]
    [CommRing A] [Algebra K A] [Algebra.FiniteType K A] {G : AffineGroup K A}
    [CommRing R] [Algebra K R] [CommRing S] [Algebra K S]
    (U : G.Cochains R) (V : G.Cochains S) (s : G.Smooth)

/-- What it means for the comparison to preserve the manuscript constructions. -/
structure Canonical (u : Local.ChainEquiv U.D V.D) : Prop where
  linear : ∀ ℓ, u.e (U.linear ℓ) = V.linear ℓ
  graded : ∀ q x, u.e x ∈ V.part q ↔ x ∈ U.part q
  equations : U.D.equations.map u.e = V.D.equations
  radical : U.D.equations.radical.map u.e = V.D.equations.radical
  restriction : ∀ x, u.cone (U.D.restrict x) = V.D.restrict (u.e x)
  evaluation : ∀ x, u.cone (U.D.eval x) = V.D.eval (u.cohomology x)
  cup : ∀ x, u.cohomology (U.fromExt x) = V.fromExt x
  cohomology_graded : ∀ q x, u.cohomology x ∈ V.degree q ↔ x ∈ U.degree q
  cone_graded : ∀ q x, u.cone x ∈ V.coneDegree q ↔ x ∈ U.coneDegree q
  initial : ∀ q (a : A) (ha : a ∈ G.m ^ q), u.e (U.initial s a ha) = V.initial s a ha
  symbols : ∀ q (a : fixedRing G.σ.toRingHom) (ha : a.val ∈ G.m ^ q),
    u.cohomology (U.D.cls (U.initialCycle s a ha)) = V.D.cls (V.initialCycle s a ha)
  adjoint : RationalIso U.adjoint V.adjoint u.e
  cone : RationalIso (U.coneAction s) (V.coneAction s) u.cone
  cohomology : RationalIso U.cupAction V.cupAction u.cohomology

theorem change_canonical : U.Canonical V s (U.changeChain V) :=
  ⟨U.change_linear V,fun _ _ => U.change_mem V,(U.changeChain V).equations,
    (U.changeChain V).radical,(U.changeChain V).cone_restrict,(U.changeChain V).cone_eval,
    U.change_fromExt V,U.change_cohomology_mem V,U.change_cone_mem V,
    fun _ _ ha => U.initial_change s V ha,fun _ => U.initialClass_change s V,
    rationalIso_of_equivariant (U.adjoint_change V),rationalIso_of_equivariant (U.cone_change s V),
    rationalIso_of_equivariant (U.cup_change V)⟩

/-- Fixing the dual generators alone forces the entire comparison. -/
theorem change_forced (u : Local.ChainEquiv U.D V.D)
    (h : ∀ ℓ, u.e (U.linear ℓ) = V.linear ℓ) : u = U.changeChain V := by
  have he : u.e = U.change V :=
    AlgEquiv.ext (fun x => DFunLike.congr_fun (U.change_unique V u.e.toAlgHom h) x)
  cases u
  dsimp only at he
  subst_vars
  rfl

theorem basis_independence : ∃! u : Local.ChainEquiv U.D V.D, U.Canonical V s u :=
  ⟨U.changeChain V,U.change_canonical V s,fun u h => U.change_forced V u h.linear⟩

/-- All three equivalences with the same defining formulas, in every
realization and over the original ground field. -/
theorem evaluation_and_symbols (r : G.Reductive) :
    (∃! _ : U.Maps r.smooth, True) ∧ ∀ e : U.Maps r.smooth, U.Properties e :=
  ⟨U.unique_maps r,U.properties r⟩

end
end CharTwo.AffineGroup.Cochains

#print axioms CharTwo.AffineGroup.polynomial_universal
#print axioms CharTwo.SymmetricModel.baseChange_part
#print axioms CharTwo.SymmetricModel.part_iff_scaling
#print axioms CharTwo.SymmetricModel.part_unique
#print axioms CharTwo.AffineGroup.polynomialModel_D
#print axioms CharTwo.AffineGroup.basisChain_initial
#print axioms CharTwo.AffineGroup.Cochains.D_existsUnique
#print axioms CharTwo.AffineGroup.Cochains.D_tensor
#print axioms CharTwo.AffineGroup.Cochains.D_test_unique
#print axioms CharTwo.AffineGroup.Cochains.conePoints
#print axioms CharTwo.AffineGroup.cotangentIso_pair
#print axioms CharTwo.AffineGroup.adic_universal
#print axioms CharTwo.AffineGroup.Cochains.initialIso_class
#print axioms CharTwo.AffineGroup.Cochains.initialIso_rational
#print axioms CharTwo.AffineGroup.Cochains.orderSymbol_rational
#print axioms CharTwo.AffineGroup.Cochains.basis_independence
#print axioms CharTwo.AffineGroup.Cochains.mapsEquiv
#print axioms CharTwo.AffineGroup.Cochains.evaluation_and_symbols
#print axioms CharTwo.AffineGroup.Cochains.natural
