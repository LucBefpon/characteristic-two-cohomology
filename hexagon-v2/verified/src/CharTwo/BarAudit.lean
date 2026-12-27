import CharTwo.BarGroupResolution

/-! Audit of normalized cohomology, the PBW comparison, injective
resolutions and the identification with derived restriction. -/

open CharTwo CharTwo.Bar CharTwo.AffineGroup

#print axioms Bar.d_sq
#print axioms Bar.d_mul
#print axioms Bar.cup_append
#print axioms Bar.degree_independent
#print axioms Bar.degree_exhaustive
#print axioms Bar.map_comp
#print axioms Bar.diagonal_chain
#print axioms Bar.eval_diagonal
#print axioms Bar.PBW.partition
#print axioms Bar.PBW.lower_product
#print axioms Bar.PBW.d_cut
#print axioms Bar.PBW.critical_coeff
#print axioms Bar.PBW.kernel_exact
#print axioms Bar.comparison
#print axioms Bar.comparison_degree
#print axioms Bar.comparison_natural
#print axioms Resolution.is_resolution
#print axioms Resolution.homEquiv
#print axioms Resolution.homEquiv_d
#print axioms Resolution.homEquiv_degree
#print axioms Resolution.restricted_composition
#print axioms Resolution.homotopic_lift
#print axioms Resolution.extEquiv
#print axioms Resolution.extEquiv_degree
#print axioms Resolution.homogeneous_class_iff
#print axioms Resolution.restrictExt_iff
#print axioms FiniteGroup.actionEquiv
#print axioms FiniteGroup.equivariant_iff
#print axioms FiniteGroup.injective_of_module
#print axioms FiniteGroup.representation_resolution
#print axioms FiniteGroup.cochains_iff
#print axioms FiniteGroup.chain_maps_iff
#print axioms FiniteGroup.equivariant_homotopy_iff
#print axioms FiniteGroup.pullRep_coact
#print axioms FiniteGroup.pull_ext_iff
#print axioms AffineGroup.barExt
#print axioms AffineGroup.barExt_degree
#print axioms AffineGroup.extComparison
#print axioms AffineGroup.extComparison_degree
#print axioms AffineGroup.extComparison_cls
#print axioms AffineGroup.diagonal_at_tangent
#print axioms AffineGroup.first_injective_resolution
#print axioms Hom.pullExt_barExt
#print axioms Hom.pullExt_degree
#print axioms Hom.pullResolution_intertwines
#print axioms Hom.pullResolution_differential
#print axioms Hom.pullResolution_start
#print axioms Hom.pullH_iff
#print axioms Bar.Relative.pull_d
#print axioms Bar.Relative.diagonal_pull
#print axioms AffineGroup.barAdj_eq
#print axioms AffineGroup.bar_first
#print axioms AffineGroup.barMatrix_preserves
#print axioms AffineGroup.barMatrix_diagonal
#print axioms AffineGroup.barTestMatrix_expansion
#print axioms AffineGroup.cup_action_bar
#print axioms AffineGroup.cup_action_bar_test
