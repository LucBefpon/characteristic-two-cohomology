import CharTwo.FamilyFields

/-!
# Axiom audit for strengthened Section 11 (`CharTwo.FamilyFields`)

Every main declaration in `FamilyFieldsScalar`, `FamilyFieldsSplitting`,
`FamilyFieldsTotal`, `FamilyFieldsFibers`, `FamilyFieldsCorollary`,
`FamilyFieldsRow`, `FamilyFieldsHeight`, `FamilyFieldsHeightGraded`,
and the umbrella theorem `CharTwo.familyFieldsTheorem` depends only on
`[propext, Classical.choice, Quot.sound]`.
-/

-- Umbrella theorem
#print axioms CharTwo.familyFieldsTheorem

-- Part 1: Scalar extension of extended Rees algebra
#print axioms CharTwo.FamilyFields.reesIncl
#print axioms CharTwo.FamilyFields.reesIncl_extends
#print axioms CharTwo.FamilyFields.extendRees
#print axioms CharTwo.FamilyFields.extendRees_polynomial
#print axioms CharTwo.FamilyFields.scalarTateRees
#print axioms CharTwo.FamilyFields.scalarTateRees_extends
#print axioms CharTwo.FamilyFields.extendTateRees
#print axioms CharTwo.FamilyFields.extendTateRees_t
#print axioms CharTwo.FamilyFields.extendTateRees_polynomial
#print axioms CharTwo.FamilyFields.extendTateRees_smul_poly

-- Part 1: Total ring over every characteristic-two field
#print axioms CharTwo.FamilyFields.tateRees_ringConclusion_closed
#print axioms CharTwo.FamilyFields.tateRees_ringConclusion
#print axioms CharTwo.FamilyFields.tateRees_normalGorensteinDomain
#print axioms CharTwo.FamilyFields.tateRees_finiteType
#print axioms CharTwo.FamilyFields.tateRees_isDomain
#print axioms CharTwo.FamilyFields.tateRees_isIntegrallyClosed
#print axioms CharTwo.FamilyFields.tateRees_gorenstein
#print axioms CharTwo.FamilyFields.tateRees_gorenstein_atPrime
#print axioms CharTwo.FamilyFields.relativeHomology_normalGorensteinDomain

-- Part 1: All scheme fibers over every characteristic-two field
#print axioms CharTwo.FamilyFields.residueField_charP
#print axioms CharTwo.FamilyFields.asIdeal_eq_span_X
#print axioms CharTwo.FamilyFields.residueAtZeroEquiv
#print axioms CharTwo.FamilyFields.isUnit_X_residueField
#print axioms CharTwo.FamilyFields.fiberAwayZeroEquiv
#print axioms CharTwo.FamilyFields.fiberAtZeroEquivFirstExt
#print axioms CharTwo.FamilyFields.fiberAtZeroEquivH
#print axioms CharTwo.FamilyFields.fiber_normalGorensteinDomain

-- Part 2: Splitting domain, F-finite equivalence, normality, descent, Corollary 11.2
#print axioms CharTwo.FamilyFields.SplittingDomain.strong
#print axioms CharTwo.FamilyFields.SplittingDomain.of_strong
#print axioms CharTwo.FamilyFields.SplittingDomain.of_stronglyFRegular
#print axioms CharTwo.FamilyFields.stronglyFRegular_iff_splittingDomain
#print axioms CharTwo.FamilyFields.SplittingDomain.of_equiv
#print axioms CharTwo.FamilyFields.strong_isIntegrallyClosed
#print axioms CharTwo.FamilyFields.SplittingDomain.isIntegrallyClosed
#print axioms CharTwo.FamilyFields.descendSplit
#print axioms CharTwo.FamilyFields.SplittingDomain.descend_of_retraction
#print axioms CharTwo.FamilyFields.SplittingDomain.descend
#print axioms CharTwo.FamilyFields.SplittingDomain.descend_extends
#print axioms CharTwo.FamilyFields.firstExt_splittingDomain
#print axioms CharTwo.FamilyFields.cup_splittingDomain
#print axioms CharTwo.FamilyFields.tate_splittingDomain
#print axioms CharTwo.FamilyFields.tateRees_splittingDomain
#print axioms CharTwo.FamilyFields.relativeHomology_splittingDomain
#print axioms CharTwo.FamilyFields.fiber_splittingDomain
#print axioms CharTwo.FamilyFields.arbitraryFieldSplitting
#print axioms CharTwo.FamilyFields.imperfectF2_not_square
#print axioms CharTwo.FamilyFields.sl2_imperfectF2_witness

-- Part 3.1: Equation `eq:row` and `SL₄` height-12 degree-cutoff illustration
#print axioms CharTwo.FamilyFields.rowOrder_support
#print axioms CharTwo.FamilyFields.rowOrder_mem_iff
#print axioms CharTwo.FamilyFields.rowOrder_cartan_iff
#print axioms CharTwo.FamilyFields.rowOrderEquiv
#print axioms CharTwo.FamilyFields.rowOrderEquiv_action
#print axioms CharTwo.FamilyFields.sl4_height12_cutoff_five
#print axioms CharTwo.FamilyFields.sl4_height12_retained_and_removed
#print axioms CharTwo.FamilyFields.sl4_aboveRow_twelve_five
#print axioms CharTwo.FamilyFields.sl4_twelve_retained_and_removed
#print axioms CharTwo.FamilyFields.sl4_orderPiece_twelve_five

-- Part 3.2: Displayed height-graded Rees algebra `gr_W (R^{(-1)}) ≃ CartanRees d`
#print axioms CharTwo.FamilyFields.familyHeight_eq_coeffHeight
#print axioms CharTwo.FamilyFields.cartanReesTerm_one
#print axioms CharTwo.FamilyFields.cartanReesTerm_mul
#print axioms CharTwo.FamilyFields.cartanReesTerm_height
#print axioms CharTwo.FamilyFields.mem_cartanReesSummand_iff
#print axioms CharTwo.FamilyFields.cartanRees_isInternal
#print axioms CharTwo.FamilyFields.familyHeightEquivKOf
#print axioms CharTwo.FamilyFields.familyHeightEquivKOf_grade
#print axioms CharTwo.FamilyFields.familyHeightEquivOf
#print axioms CharTwo.FamilyFields.familyHeightEquiv
#print axioms CharTwo.FamilyFields.CartanReesTranslates.smul_polynomial
#print axioms CharTwo.FamilyFields.cartanReesTranslates_unique
#print axioms CharTwo.FamilyFields.familyHeight_rational
#print axioms CharTwo.FamilyFields.displayedHeightGraded
