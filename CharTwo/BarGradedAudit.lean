import CharTwo.BarGraded

/-! # Axiom checks for the direct sum interpretations of Theorems A and B -/

#print axioms CharTwo.AffineGroup.orderSum_type
#print axioms CharTwo.AffineGroup.Flag.Data.heightSum_type
#print axioms CharTwo.AffineGroup.Flag.Data.sectionSum_type

#print axioms CharTwo.ExternalPieces.gradedRing
#print axioms CharTwo.ExternalPieces.gradedAlgebra
#print axioms CharTwo.ExternalPieces.combine_bijective
#print axioms CharTwo.ExternalPieces.equiv
#print axioms CharTwo.SumExtension.equiv
#print axioms CharTwo.ExternalPieces.equiv_component
#print axioms CharTwo.ExternalPieces.equiv_range

#print axioms CharTwo.AffineGroup.Representation.directAction_of_insert
#print axioms CharTwo.AffineGroup.Representation.quotientAction_of_terms

#print axioms CharTwo.Increasing.stepClass_zero_iff
#print axioms CharTwo.Increasing.stepEquiv
#print axioms CharTwo.Increasing.stepQuotient_trivial_iff
#print axioms CharTwo.Increasing.stepSumEquiv
#print axioms CharTwo.Increasing.stepTerm_mul
#print axioms CharTwo.Increasing.stepTerm_one
#print axioms CharTwo.Increasing.stepSumEquiv_grade
#print axioms CharTwo.Increasing.stepSumEquiv_component

#print axioms CharTwo.Increasing.stepPart_rees
#print axioms CharTwo.Increasing.stepInduced_iff
#print axioms CharTwo.Increasing.StepInduced.quotients

#print axioms CharTwo.IndexedAlgebra.sectionSumEquiv
#print axioms CharTwo.IndexedAlgebra.sectionSumEquiv_coeff
#print axioms CharTwo.IndexedAlgebra.section_mul
#print axioms CharTwo.IndexedAlgebra.section_one

#print axioms CharTwo.AffineGroup.orderInto_negative
#print axioms CharTwo.AffineGroup.orderInto_multiply
#print axioms CharTwo.AffineGroup.orderSumEquiv
#print axioms CharTwo.AffineGroup.orderTerm_zero_iff
#print axioms CharTwo.AffineGroup.orderTerm_mul
#print axioms CharTwo.AffineGroup.orderTerm_one
#print axioms CharTwo.AffineGroup.orderSummand_negative
#print axioms CharTwo.AffineGroup.orderZeroEquiv
#print axioms CharTwo.AffineGroup.orderSummand_zero

#print axioms CharTwo.AffineGroup.orderRepresentative_onto
#print axioms CharTwo.AffineGroup.orderRepresentative_eq_iff
#print axioms CharTwo.AffineGroup.orderRepresentative_mul

#print axioms CharTwo.AffineGroup.Reductive.orderSumSymbol
#print axioms CharTwo.AffineGroup.Reductive.orderSumSymbol_initial
#print axioms CharTwo.AffineGroup.Reductive.orderSumSymbol_product
#print axioms CharTwo.AffineGroup.Reductive.orderSumSymbol_formula
#print axioms CharTwo.AffineGroup.Reductive.orderSumSymbol_degree
#print axioms CharTwo.AffineGroup.Reductive.orderSumSymbol_unique
#print axioms CharTwo.AffineGroup.Reductive.orderSumSymbol_rational
#print axioms CharTwo.AffineGroup.Reductive.directOrder

#print axioms CharTwo.AffineGroup.OrderInduced.quotients
#print axioms CharTwo.AffineGroup.OrderInduced.frobenius
#print axioms CharTwo.AffineGroup.Reductive.untwistOrderSymbol

#print axioms CharTwo.AffineGroup.Hom.pullOrderSum_lmap
#print axioms CharTwo.AffineGroup.Hom.pullOrderSum_component
#print axioms CharTwo.AffineGroup.Hom.pullOrderSum_term
#print axioms CharTwo.AffineGroup.Hom.pullOrderSum_comp
#print axioms CharTwo.AffineGroup.Hom.pullOrderSum_id
#print axioms CharTwo.AffineGroup.Reductive.orderSumSymbol_natural
#print axioms CharTwo.AffineGroup.Hom.orderSum_over
#print axioms CharTwo.AffineGroup.Isomorphism.orderSum_graded

#print axioms CharTwo.AffineGroup.extendOrderSum
#print axioms CharTwo.AffineGroup.extendOrderSum_degree
#print axioms CharTwo.AffineGroup.extendOrderQuotient
#print axioms CharTwo.AffineGroup.extendOrderQuotient_class
#print axioms CharTwo.AffineGroup.Hom.pullOrderQuotient_tensor
#print axioms CharTwo.AffineGroup.Hom.pullOrderSum_tensor
#print axioms CharTwo.AffineGroup.Reductive.orderSumSymbol_tensor
#print axioms CharTwo.AffineGroup.Reductive.orderSum_coaction

#print axioms CharTwo.AffineGroup.Flag.Data.section_mul
#print axioms CharTwo.AffineGroup.Flag.Data.heightTerm_mul
#print axioms CharTwo.AffineGroup.Flag.Data.heightTerm_zero_iff
#print axioms CharTwo.AffineGroup.Flag.Data.heightSum_piece

#print axioms CharTwo.AffineGroup.Flag.Data.HeightIso.direct_height_iff
#print axioms CharTwo.AffineGroup.Flag.Data.HeightIso.direct_induced
#print axioms CharTwo.AffineGroup.Flag.Data.HeightIso.W_negative
#print axioms CharTwo.AffineGroup.Flag.Data.HeightIso.heightZeroEquiv
#print axioms CharTwo.AffineGroup.Flag.Data.HeightIso.zeroClassEquiv
#print axioms CharTwo.AffineGroup.Flag.Data.HeightIso.W_zero_iff

#print axioms CharTwo.AffineGroup.Flag.Data.SectionAction.translate
#print axioms CharTwo.AffineGroup.Flag.Data.HeightIso.direct_rational
#print axioms CharTwo.AffineGroup.Flag.Data.HeightIso.directSection_mul
#print axioms CharTwo.AffineGroup.Flag.Data.HeightIso.directSection_height
#print axioms CharTwo.AffineGroup.Flag.Data.HeightIso.directSection_induced
#print axioms CharTwo.AffineGroup.Flag.Data.HeightIso.directSection_test

#print axioms CharTwo.AffineGroup.Flag.Data.SchemeUpperIso.embedding_upper
#print axioms CharTwo.AffineGroup.Flag.Data.SchemeUpperIso.monomialAction_single
#print axioms CharTwo.AffineGroup.Flag.Data.SchemeUpperIso.monomialAction_test
#print axioms CharTwo.AffineGroup.Flag.Data.SchemeUpperIso.upperAction_val

#print axioms CharTwo.AffineGroup.Flag.Data.HeightIso.presentation
#print axioms CharTwo.AffineGroup.Flag.Data.HeightIso.degrees
#print axioms CharTwo.AffineGroup.Flag.Data.directTate
#print axioms CharTwo.AffineGroup.Flag.Data.directExt
#print axioms CharTwo.AffineGroup.Flag.Data.directCup

#print axioms CharTwo.AffineGroup.RationalIso.directHeights_term
#print axioms CharTwo.AffineGroup.RationalIso.directHeights_piece
#print axioms CharTwo.AffineGroup.RationalIso.directHeights_equivariant

#print axioms CharTwo.AffineGroup.Flag.Data.iteratedSymbol_term
#print axioms CharTwo.AffineGroup.Flag.Data.iteratedSymbol_height
#print axioms CharTwo.AffineGroup.Flag.Data.iteratedSymbol_degree
#print axioms CharTwo.AffineGroup.Flag.Data.iteratedSymbol_equivariant
#print axioms CharTwo.AffineGroup.Flag.Data.directIterated
