import CharTwo.SymbolAdjunction

/-!
# Verification of the induction convention in Theorem B

The manuscript uses induction from the opposite Borel. The section
law is right translation by the inverse, and the left action on
functions is pullback by the inverse. The adjunction independently
checks both inverses. In the notation of the introduction, evaluation
at one identifies Hom from V to ∇(λ) with Hom from the restricted V
to the line of character λ. Its inverse evaluates a functional at
g⁻¹ acting on the input vector.

## Dependencies and scope

* `SymbolAdjunctionMaps` and `SymbolAdjunctionCoefficient` use rational
  maps of coactions, restriction to arbitrary group schemes, and the
  actual one-dimensional character representation. Coefficients are
  tested on every algebra, including algebras with nilpotents.
* `SymbolAdjunctionRegular` proves the regular-module adjunction using
  the generic point. `SymbolAdjunctionSections` restricts this to the
  character law. `SymbolAdjunctionNatural` proves naturality in the
  inducing line and uniqueness of a realization. These steps do not
  require density of points or finiteness of the source module.
* `SymbolAdjunctionUniversal` constructs the general character induction
  functor and the rational structure on its sections. Stability is
  proved on a tensor product test algebra. This part applies to any
  homomorphism of affine group schemes over a field.
* `SymbolAdjunctionBorel` uses `SymbolSchemeTests` and the rational
  section action from `VertexInducedAction` to realize each actual
  costandard module. `SymbolAdjunction` gives the full comparison for
  the opposite Borel in the theorem and in arbitrary presentations.
  Every integral character is allowed.
* `SymbolAdjunctionTensor` and `SymbolAdjunctionCartan` verify that
  multiplication of sections gives the tensor product of functionals
  under this adjunction. They identify the resulting multiplication
  with the product in the specific direct sum used in Theorem B.
-/

open CharTwo CharTwo.AffineGroup
#print axioms Representation.homSpace_test
#print axioms Representation.line_iff
#print axioms Representation.coeff_test
#print axioms Representation.regularEquiv
#print axioms SectionModel.reciprocity
#print axioms SectionModel.natural
#print axioms SectionModel.natural_target
#print axioms SectionModel.unique
#print axioms Hom.sections_stable
#print axioms Hom.inductionAdjunction
#print axioms Hom.canonical_unique
#print axioms Flag.Data.adjunction
#print axioms Flag.Data.adjunction_apply
#print axioms Flag.Data.adjunction_inverse
#print axioms Flag.Data.adjunction_inverse_test
#print axioms Flag.Data.adjunction_natural
#print axioms Flag.Data.adjunction_natural_inverse
#print axioms Flag.Data.lowerCharacter_extends
#print axioms Flag.Data.induction_adjunction
#print axioms Flag.Data.induction_adjunction_at
#print axioms Flag.Data.cartanPair
#print axioms Flag.Data.cartanPair_test
#print axioms Flag.Data.cartanPair_incl
#print axioms Flag.Data.adjunction_product
#print axioms Flag.Data.adjunction_inverse_product
