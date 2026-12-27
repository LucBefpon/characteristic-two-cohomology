import CharTwo.Highest

/-!
# Axiom audit for `CharTwo/Highest*.lean`

Verifies that every main declaration across all four formalized manuscript additions
depends solely on the standard Lean axioms `[propext, Classical.choice, Quot.sound]`.
-/

-- Umbrella theorem
#print axioms CharTwo.highestTheorem

-- Part 1: Lemma 2.2 (`eq:transverse`, Borel density in `V_-`, stabilizers, `SL₂` remark)
#print axioms CharTwo.Highest.transverse
#print axioms CharTwo.Highest.transverse_cascade
#print axioms CharTwo.Highest.finrank_Vminus
#print axioms CharTwo.Highest.finrank_adImage_and_LK
#print axioms CharTwo.Highest.borel_orbit_dense_Vminus
#print axioms CharTwo.Highest.borel_orbit_dense_Vminus'
#print axioms CharTwo.Highest.Γ_saturated
#print axioms CharTwo.Highest.T₀_torus
#print axioms CharTwo.Highest.borel_centralizer_n_iff
#print axioms CharTwo.Highest.borel_inter_stabilizer_n
#print axioms CharTwo.Highest.borel_inter_stabilizer_n_radical
#print axioms CharTwo.Highest.borel_centralizer_X_iff
#print axioms CharTwo.Highest.borel_inter_stabilizer_X
#print axioms CharTwo.Highest.borel_inter_stabilizer_X_radical
#print axioms CharTwo.Highest.sl2_T0_vs_Tw0

-- Part 2: Proposition 10.7 (`prop:highest`, `eq:highest`, rank-1 remark)
#print axioms CharTwo.Highest.extremalCoeff
#print axioms CharTwo.Highest.extremalCoeff_at_n
#print axioms CharTwo.Highest.extremalCoeff_mul
#print axioms CharTwo.Highest.extremalCoeff_inv
#print axioms CharTwo.Highest.extremalCoeff_order
#print axioms CharTwo.Highest.initialForm
#print axioms CharTwo.Highest.initialForm_mem_Q_B
#print axioms CharTwo.Highest.initialForm_upperFixed
#print axioms CharTwo.Highest.initialForm_torus_weight
#print axioms CharTwo.Highest.initialForm_at_X
#print axioms CharTwo.Highest.initialForm_cycle_of_Γ
#print axioms CharTwo.Highest.mvPolynomial_exists_sq_of_pderiv_zero
#print axioms CharTwo.Highest.qbu_weight_structure
#print axioms CharTwo.Highest.qbu_exists_generator
#print axioms CharTwo.Highest.qbuGenerator_sq
#print axioms CharTwo.Highest.qbuGenerator_homogeneous
#print axioms CharTwo.Highest.qbuGenerator_even_degree
#print axioms CharTwo.Highest.qbu_weight_finrank
#print axioms CharTwo.Highest.qbu_weight_eq_bot_of_not_mem
#print axioms CharTwo.Highest.qbuEquiv
#print axioms CharTwo.Highest.qbuEquiv_coeff
#print axioms CharTwo.Highest.qbuEquiv_weight
#print axioms CharTwo.Highest.Λ_K_even_iff
#print axioms CharTwo.Highest.qbuGenerator_twice_eq_initialForm
#print axioms CharTwo.Highest.qbuCyclesToH_injective
#print axioms CharTwo.Highest.qbuCyclesToH_surjective
#print axioms CharTwo.Highest.highestCyclesEquivH
#print axioms CharTwo.Highest.highestCyclesEquivExt
#print axioms CharTwo.Highest.highestCyclesEquivH_initialForm
#print axioms CharTwo.Highest.highestCyclesEquivExt_initialForm
#print axioms CharTwo.Highest.qbuGenerator_cycle_iff
#print axioms CharTwo.Highest.qbu_cycle_iff
#print axioms CharTwo.Highest.QBUCycles_eq_iSup_even
#print axioms CharTwo.Highest.sl2_qbu_rank_one
#print axioms CharTwo.Highest.pgl2_qbu_rank_one

-- Part 3: Section 9 reduced tangent cone of `I` at `1`
#print axioms CharTwo.Highest.ker_tangentConeMap
#print axioms CharTwo.Highest.tangentConeEquiv
#print axioms CharTwo.Highest.polyD_equations_le_involutionInitialIdeal
#print axioms CharTwo.Highest.involutionInitialIdeal_le_cone_radical
#print axioms CharTwo.Highest.involutionInitialIdeal_radical_eq
#print axioms CharTwo.Highest.reducedTangentConeEquiv
#print axioms CharTwo.Highest.reducedTangentConeEquiv_homogeneous

-- Part 4: Example 10.3 (`ex:sl2`) Lie derivations & Tate pullbacks
#print axioms CharTwo.Highest.eulerDeriv_eq_zero_iff
#print axioms CharTwo.Highest.sl2_cone_unique_form
#print axioms CharTwo.Highest.sl2_cone_derivs
#print axioms CharTwo.Highest.sl2_cone_lieInvariants_iff
#print axioms CharTwo.Highest.gl2_cone_unique_form
#print axioms CharTwo.Highest.gl2_cone_derivs
#print axioms CharTwo.Highest.gl2_cone_lieInvariants_iff
#print axioms CharTwo.Highest.pgl2_cone_derivs
#print axioms CharTwo.Highest.pgl2_cone_lieInvariants_iff
#print axioms CharTwo.Highest.sl2_generators_mu2_character
#print axioms CharTwo.Highest.tate_pullbacks_and_symbols
