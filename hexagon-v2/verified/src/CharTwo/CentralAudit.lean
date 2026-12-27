import CharTwo.CentralDescent

/-!
# Axiom audit for Section 8 (Central descent)

Prints the axiom dependencies of the umbrella theorem `CharTwo.centralDescent`
and every major endpoint across `CharTwo.Central*`. All declarations should
depend solely on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

#print axioms CharTwo.centralDescent

-- Central isogeny basics and scheme-theoretic invariants
#print axioms CharTwo.AffineGroup.CentralIsogeny.pull_injective
#print axioms CharTwo.AffineGroup.CentralIsogeny.rightInvariants_eq
#print axioms CharTwo.AffineGroup.CentralIsogeny.leftInvariants_eq
#print axioms CharTwo.AffineGroup.CentralIsogeny.kernelFixed_leftRegular
#print axioms CharTwo.AffineGroup.CentralIsogeny.kernelFixed_tate
#print axioms CharTwo.AffineGroup.CentralIsogeny.kernelFixed_ext
#print axioms CharTwo.AffineGroup.CentralIsogeny.kernelFixed_cup

-- Proposition `prop:centralimages` (`eq:images`)
#print axioms CharTwo.AffineGroup.CentralIsogeny.pullT_injective
#print axioms CharTwo.AffineGroup.CentralIsogeny.pullExt_injective
#print axioms CharTwo.AffineGroup.CentralIsogeny.pullH_injective
#print axioms CharTwo.AffineGroup.CentralIsogeny.pullT_untwist_range
#print axioms CharTwo.AffineGroup.CentralIsogeny.pullExt_untwist_range
#print axioms CharTwo.AffineGroup.CentralIsogeny.pullH_untwist_range
#print axioms CharTwo.AffineGroup.CentralIsogeny.pullT_range_eq
#print axioms CharTwo.AffineGroup.CentralIsogeny.pullExt_range_eq
#print axioms CharTwo.AffineGroup.CentralIsogeny.pullH_range_eq
#print axioms CharTwo.AffineGroup.CentralIsogeny.pullTEquiv
#print axioms CharTwo.AffineGroup.CentralIsogeny.pullExtEquiv
#print axioms CharTwo.AffineGroup.CentralIsogeny.pullHEquiv

-- Order strictness and associated-graded descent
#print axioms CharTwo.AffineGroup.CentralIsogeny.pullT_strict_orderAt
#print axioms CharTwo.AffineGroup.CentralIsogeny.pullT_comap_orderAt
#print axioms CharTwo.AffineGroup.CentralIsogeny.pullOrderSum_injective
#print axioms CharTwo.AffineGroup.CentralIsogeny.pullGrT_injective
#print axioms CharTwo.AffineGroup.CentralIsogeny.pullOrderSum_range_eq
#print axioms CharTwo.AffineGroup.CentralIsogeny.pullGrT_range_eq
#print axioms CharTwo.AffineGroup.CentralIsogeny.pullOrderSumEquiv
#print axioms CharTwo.AffineGroup.CentralIsogeny.pullGrTEquiv
#print axioms CharTwo.AffineGroup.CentralIsogeny.pullOrderSumEquiv_symbol

-- Split torus vanishing and product reduction
#print axioms CharTwo.AffineGroup.splitTorus_reductive
#print axioms CharTwo.AffineGroup.splitTorus_isSplitTorus
#print axioms CharTwo.AffineGroup.IsSplitTorus.H_equiv_field
#print axioms CharTwo.AffineGroup.IsSplitTorus.FirstExt_equiv_field
#print axioms CharTwo.AffineGroup.IsSplitTorus.T_equiv_field
#print axioms CharTwo.AffineGroup.IsSplitTorus.orderAt_pos_eq_bot
#print axioms CharTwo.AffineGroup.splitTorus_H_equiv
#print axioms CharTwo.AffineGroup.splitTorus_FirstExt_equiv
#print axioms CharTwo.AffineGroup.splitTorus_T_equiv
#print axioms CharTwo.AffineGroup.splitTorus_orderAt_pos
#print axioms CharTwo.AffineGroup.prodGroup_reductive
#print axioms CharTwo.AffineGroup.prod_pullTEquiv
#print axioms CharTwo.AffineGroup.prod_orderAt_iff
#print axioms CharTwo.AffineGroup.prod_inclLeft_orderAt_iff
#print axioms CharTwo.AffineGroup.prod_pullOrderSumEquiv
#print axioms CharTwo.AffineGroup.prod_pullGrTEquiv
#print axioms CharTwo.AffineGroup.prod_pullExtEquiv
#print axioms CharTwo.AffineGroup.prod_pullHEquiv

-- Concrete verification on the nonreduced `μ₂`-cover `SL₂ → PGL₂`
#print axioms CharTwo.PGL2.projection_centralIsogeny
#print axioms CharTwo.PGL2.projection_unmodified_top
#print axioms CharTwo.PGL2.projection_untwisted_proper
#print axioms CharTwo.PGL2.projection_frobenius_proper
#print axioms CharTwo.PGL2.projection_order_strict
