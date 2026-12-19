import CharTwo.BarNerve

/-! # Axiom checks for the regular cochain comparison -/

-- The deformation retraction on the distribution bar complex
#print axioms CharTwo.Bar.Nerve.inc_res_iff
#print axioms CharTwo.Bar.Nerve.res_inc
#print axioms CharTwo.Bar.Nerve.delta_mul
#print axioms CharTwo.Bar.Nerve.delta_sq
#print axioms CharTwo.Bar.Nerve.res_delta
#print axioms CharTwo.Bar.Nerve.inc_d
#print axioms CharTwo.Bar.Nerve.hom_mem
#print axioms CharTwo.Bar.Nerve.hom_inc
#print axioms CharTwo.Bar.Nerve.res_hom
#print axioms CharTwo.Bar.Nerve.normalization
#print axioms CharTwo.Bar.Nerve.normalized_boundary
#print axioms CharTwo.Bar.Nerve.comparison_degree
#print axioms CharTwo.Bar.Nerve.comparison_natural
#print axioms CharTwo.Bar.Nerve.pull_hom

-- Representability, normalization and operations on regular functions
#print axioms CharTwo.Bar.Nerve.powersEquiv
#print axioms CharTwo.Bar.Nerve.atTuple_tuple
#print axioms CharTwo.Bar.Nerve.Regular.eval_natural
#print axioms CharTwo.Bar.Nerve.Regular.eval_ext
#print axioms CharTwo.Bar.Nerve.Regular.represent
#print axioms CharTwo.Bar.Nerve.coefficient_eq_iff
#print axioms CharTwo.Bar.Nerve.coefficient_onto
#print axioms CharTwo.Bar.Nerve.functions
#print axioms CharTwo.Bar.Nerve.degreeFunctions
#print axioms CharTwo.Bar.Nerve.functions_homogeneous
#print axioms CharTwo.Bar.Nerve.functions_normalized
#print axioms CharTwo.Bar.Nerve.Regular.eval_d
#print axioms CharTwo.Bar.Nerve.Regular.d_unique
#print axioms CharTwo.Bar.Nerve.Regular.eval_cup
#print axioms CharTwo.Bar.Nerve.Regular.eval_cup_append
#print axioms CharTwo.Bar.Nerve.mem_normal_iff
#print axioms CharTwo.Bar.Nerve.normalizedFunctions
#print axioms CharTwo.Bar.Nerve.normalizedFunctions_d
#print axioms CharTwo.Bar.Nerve.realizeBar_faces
#print axioms CharTwo.Bar.Nerve.realizeBar_cup
#print axioms CharTwo.Bar.Nerve.regularHom_eval
#print axioms CharTwo.Bar.Nerve.regularNormalization
#print axioms CharTwo.Bar.Nerve.Regular.class_eq
#print axioms CharTwo.Bar.Nerve.Regular.cohomology
#print axioms CharTwo.Bar.Nerve.Regular.cohomology_grade
#print axioms CharTwo.Bar.Nerve.Regular.cohomology_natural
#print axioms CharTwo.Bar.Nerve.Regular.eval_pullback
#print axioms CharTwo.Bar.Nerve.Regular.eval_restricted
#print axioms CharTwo.Bar.Nerve.Regular.pullback_hom
#print axioms CharTwo.Bar.Nerve.Regular.sum_incl

-- Individual powers and the ordinary quotients
#print axioms CharTwo.Bar.Nerve.Degree.eval_coboundary
#print axioms CharTwo.Bar.Nerve.Degree.unique_coboundary
#print axioms CharTwo.Bar.Nerve.Degree.eval_blocks
#print axioms CharTwo.Bar.Nerve.Degree.coboundary_sq
#print axioms CharTwo.Bar.Nerve.Degree.coboundary_zero
#print axioms CharTwo.Bar.Nerve.Degree.normalized_iff
#print axioms CharTwo.Bar.Nerve.Degree.normalized_zero
#print axioms CharTwo.Bar.Nerve.Degree.normalEquiv
#print axioms CharTwo.Bar.Nerve.Degree.normalEquiv_blocks
#print axioms CharTwo.Bar.Nerve.Degree.normalEquiv_coboundary
#print axioms CharTwo.Bar.Nerve.Degree.closed_zero
#print axioms CharTwo.Bar.Nerve.Degree.exactSpace_zero
#print axioms CharTwo.Bar.Nerve.Degree.exactSpace_succ
#print axioms CharTwo.Bar.Nerve.Degree.exactSpace_iff
#print axioms CharTwo.Bar.Nerve.Degree.gradeEquiv
#print axioms CharTwo.Bar.Nerve.Degree.gradeEquiv_class
#print axioms CharTwo.Bar.Nerve.Degree.classMap_eq
#print axioms CharTwo.Bar.Nerve.Degree.degree_zero
#print axioms CharTwo.Bar.Nerve.Degree.eval_pullPower
#print axioms CharTwo.Bar.Nerve.Degree.pullPower_d
#print axioms CharTwo.Bar.Nerve.Degree.pullPower_blocks
#print axioms CharTwo.Bar.Nerve.Degree.cupClasses_class
#print axioms CharTwo.Bar.Nerve.Degree.pullClasses_class
#print axioms CharTwo.Bar.Nerve.Degree.pullClasses_cup
#print axioms CharTwo.Bar.Nerve.Degree.projection_d
#print axioms CharTwo.Bar.Nerve.Degree.projection_blocks
#print axioms CharTwo.Bar.Nerve.Degree.projection_pull
#print axioms CharTwo.Bar.Nerve.Degree.normalized_onto
#print axioms CharTwo.Bar.Nerve.Degree.normalized_exact
#print axioms CharTwo.Bar.Nerve.Degree.normalized_eq

-- The first kernel, rational actions and derived endomorphisms
#print axioms CharTwo.AffineGroup.nerveConjugate_inclusion
#print axioms CharTwo.AffineGroup.nervePowerAction_point
#print axioms CharTwo.AffineGroup.nervePowerAction_eval
#print axioms CharTwo.AffineGroup.nerveRepresentation_grade
#print axioms CharTwo.AffineGroup.nerveRepresentation_project
#print axioms CharTwo.AffineGroup.nerve_d_intertwines
#print axioms CharTwo.AffineGroup.nerveRepresentation_bar_test
#print axioms CharTwo.AffineGroup.distributions_conjugate
#print axioms CharTwo.AffineGroup.nerveEval_coact
#print axioms CharTwo.AffineGroup.nerveCoact_unique
#print axioms CharTwo.AffineGroup.nerveCoact_mul
#print axioms CharTwo.AffineGroup.nerveAlgebra
#print axioms CharTwo.AffineGroup.Hom.pullNerve_eval
#print axioms CharTwo.AffineGroup.Hom.pullNerve_d
#print axioms CharTwo.AffineGroup.Hom.pullNerve_coact
#print axioms CharTwo.AffineGroup.regularBar
#print axioms CharTwo.AffineGroup.regularExt
#print axioms CharTwo.AffineGroup.regularExt_class
#print axioms CharTwo.AffineGroup.regularExt_grade
#print axioms CharTwo.AffineGroup.firstClass_eq
#print axioms CharTwo.AffineGroup.firstDegree_independent
#print axioms CharTwo.AffineGroup.firstDegree_exhaustive
#print axioms CharTwo.AffineGroup.Hom.regularExt_pull
#print axioms CharTwo.AffineGroup.regularAction_class
#print axioms CharTwo.AffineGroup.regularAction_unique
#print axioms CharTwo.AffineGroup.nerveBarRep_test
#print axioms CharTwo.AffineGroup.nerveBarRep_retract
#print axioms CharTwo.AffineGroup.nerveBarRep_d
#print axioms CharTwo.AffineGroup.nerveHom_intertwines
#print axioms CharTwo.AffineGroup.nerveCyclesRep_quotient
#print axioms CharTwo.AffineGroup.regularExt_rational
#print axioms CharTwo.AffineGroup.regularExt_test
#print axioms CharTwo.AffineGroup.regularAction_frobenius
#print axioms CharTwo.AffineGroup.Hom.regularAction_over

-- Individual rational representations and degree-n self-Ext
#print axioms CharTwo.AffineGroup.nervePower_d
#print axioms CharTwo.AffineGroup.nervePower_projection
#print axioms CharTwo.AffineGroup.nervePowerClosedRep_inclusion
#print axioms CharTwo.AffineGroup.nerveHRep_class
#print axioms CharTwo.AffineGroup.nerveExt
#print axioms CharTwo.AffineGroup.nerveExt_class
#print axioms CharTwo.AffineGroup.nerveExt_blocks
#print axioms CharTwo.AffineGroup.nerveExt_cup
#print axioms CharTwo.AffineGroup.nerveExt_intertwines
#print axioms CharTwo.AffineGroup.nerveExt_equal
#print axioms CharTwo.AffineGroup.nerveExt_normalized
#print axioms CharTwo.AffineGroup.Hom.nerveExt_pull_class

-- Infinitesimal arguments, evaluation and symbols
#print axioms CharTwo.AffineGroup.SquareParam.independent
#print axioms CharTwo.AffineGroup.SquareParam.detect
#print axioms CharTwo.AffineGroup.nerveTangent_additive_iff
#print axioms CharTwo.AffineGroup.nerveDiagonal_iff
#print axioms CharTwo.AffineGroup.nerveDiagonal_d
#print axioms CharTwo.AffineGroup.Hom.nerveDiagonal_pull
#print axioms CharTwo.AffineGroup.nerveDiagonal_intertwines
#print axioms CharTwo.AffineGroup.regularPoly_grade
#print axioms CharTwo.AffineGroup.regularPoly_ext
#print axioms CharTwo.AffineGroup.Reductive.regularEvaluation_iff
#print axioms CharTwo.AffineGroup.Reductive.regularEvaluation_rational
#print axioms CharTwo.AffineGroup.Reductive.regularEvaluation_natural
#print axioms CharTwo.AffineGroup.Reductive.regularSymbol_formula
#print axioms CharTwo.AffineGroup.Reductive.regularSymbol_rational
#print axioms CharTwo.AffineGroup.Reductive.regularSymbol_natural
#print axioms CharTwo.AffineGroup.Reductive.regular_ring
#print axioms CharTwo.AffineGroup.Reductive.nerveExt_value
#print axioms CharTwo.AffineGroup.Reductive.nerveExt_normal_value

-- Arbitrary extension of the field
#print axioms CharTwo.AffineGroup.extendNerve_eval
#print axioms CharTwo.AffineGroup.extendNerve_d
#print axioms CharTwo.AffineGroup.extendNerve_hom
#print axioms CharTwo.AffineGroup.extendNerve_normalized_iff
#print axioms CharTwo.AffineGroup.Hom.extendNerve_natural
#print axioms CharTwo.AffineGroup.extendNervePower_project
#print axioms CharTwo.AffineGroup.extendNervePower_eval
#print axioms CharTwo.AffineGroup.scalarNervePower_point
#print axioms CharTwo.AffineGroup.extendRegularH_class
#print axioms CharTwo.AffineGroup.extendRegularH_degree
#print axioms CharTwo.AffineGroup.Hom.extendRegularH_natural
#print axioms CharTwo.AffineGroup.extendRegularH_ext
#print axioms CharTwo.AffineGroup.scalarRegularH_coaction
#print axioms CharTwo.AffineGroup.scalarNerve_coact_eval
#print axioms CharTwo.AffineGroup.scalarNerve_diagonal
#print axioms CharTwo.AffineGroup.scalarRegularH_comparison
#print axioms CharTwo.AffineGroup.Reductive.tensor_regularEvaluation
#print axioms CharTwo.AffineGroup.Reductive.tensor_regularSymbol
#print axioms CharTwo.AffineGroup.extendNervePower_d
#print axioms CharTwo.AffineGroup.extendNerveH_class
#print axioms CharTwo.AffineGroup.nerveExt_tensor
