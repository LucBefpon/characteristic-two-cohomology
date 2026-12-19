import CharTwo.ExampleSpin

/-!
# Axiom Audit for `CharTwo.Spin` (`ex:eseven` `dim = 56` and Example 10.8 `ex:spin`)

Verifies that the umbrella theorems and every main declaration across all 8 `ExampleSpin*`
modules depend solely on the standard axioms `[propext, Classical.choice, Quot.sound]`
(ZERO `sorryAx`, ZERO `Lean.ofReduceBool`, ZERO custom axioms).
-/

-- Umbrella theorems
#print axioms CharTwo.Spin.exampleSpin
#print axioms CharTwo.Spin.exampleSpin_minuscule_e7
#print axioms CharTwo.Spin.exampleSpin_cocycles

-- 1. General minuscule dimension theorem (`ExampleSpinMinuscule`)
#print axioms CharTwo.Spin.IsMinuscule.noSmallerDominant
#print axioms CharTwo.Spin.nabla_weight_le
#print axioms CharTwo.Spin.nabla_weightSpace_weyl_equiv
#print axioms CharTwo.Spin.nabla_highest_finrank_le_one
#print axioms CharTwo.Spin.minuscule_weight_mem_weylOrbit
#print axioms CharTwo.Spin.minuscule_finrank_nabla
#print axioms CharTwo.Spin.isMinuscule_finrank_nabla
#print axioms CharTwo.Spin.finrank_untwist_sub
#print axioms CharTwo.Spin.weylTranslatesBasis

-- 2. Unconditional `E₇` `dim = 56` and 56 Weyl translates basis (`ExampleSpinE7Dim`)
#print axioms CharTwo.Spin.e7_orbit_stabilizer_ratio
#print axioms CharTwo.Spin.e7_lowering_27
#print axioms CharTwo.Spin.e7_isMinuscule
#print axioms CharTwo.Spin.e7_weylOrbit_eq
#print axioms CharTwo.Spin.e7_nabla_dim_56
#print axioms CharTwo.Spin.e7_cup3_dim_56
#print axioms CharTwo.Spin.e7_ext3_dim_56
#print axioms CharTwo.Spin.e7_dim_56
#print axioms CharTwo.Spin.e7_cup3_highest_weight
#print axioms CharTwo.Spin.e7_ext3_highest_weight
#print axioms CharTwo.Spin.e7_cup3_weyl_translates_basis
#print axioms CharTwo.Spin.e7_ext3_weyl_translates_basis
#print axioms CharTwo.Spin.e7_weyl_translates_basis

-- 3. Char-2 Chevalley restricted Lie algebra differential (`ExampleSpinChevalley`)
#print axioms CharTwo.Spin.chevDer
#print axioms CharTwo.Spin.chevDer_negVar
#print axioms CharTwo.Spin.borelDer
#print axioms CharTwo.Spin.borelDer_eq_zero_of_chevDer
#print axioms CharTwo.Spin.cascadeEval
#print axioms CharTwo.Spin.posRootAction

-- 4. Simply laced minuscule root-partition theorem & group `a_λ` bridge (`ExampleSpinPartitions`)
#print axioms CharTwo.Spin.simplyLaced_norm_eq_deg
#print axioms CharTwo.Spin.simplyLaced_partition_orthogonal
#print axioms CharTwo.Spin.simplyLaced_partPoly_cocycle
#print axioms CharTwo.Spin.simplyLaced_partPoly_borel_cocycle
#print axioms CharTwo.Spin.simplyLaced_partPoly_U_invariant
#print axioms CharTwo.Spin.simplyLaced_partPoly_cascadeEval
#print axioms CharTwo.Spin.simplyLaced_unique_of_eval_one
#print axioms CharTwo.Spin.group_eval_minus_prod

-- 5. Case 1: `SL_{2m}` lower-left determinant (`ExampleSpinDeterminant`)
#print axioms CharTwo.Spin.typeA_isSimplyLaced
#print axioms CharTwo.Spin.typeA_mid_isSelfDualMinuscule
#print axioms CharTwo.Spin.permToPartA
#print axioms CharTwo.Spin.typeA_mid_partSet_card
#print axioms CharTwo.Spin.typeA_partPoly_eq_det
#print axioms CharTwo.Spin.typeA_det_cocycle

-- 6. Case 2: `D_{2m}` and `D₄` spin Pfaffians (`ExampleSpinPfaffian`)
#print axioms CharTwo.Spin.card_perfectMatching
#print axioms CharTwo.Spin.pfaffian
#print axioms CharTwo.Spin.typeD_isSimplyLaced
#print axioms CharTwo.Spin.typeD_even_spin_isSelfDualMinuscule
#print axioms CharTwo.Spin.matchingToPartD
#print axioms CharTwo.Spin.typeD_spin_partSet_card
#print axioms CharTwo.Spin.typeD_partPoly_eq_pfaffian
#print axioms CharTwo.Spin.typeD_pfaffian_cocycle
#print axioms CharTwo.Spin.pfaffian_four
#print axioms CharTwo.Spin.typeD4_spin_explicit

-- 7. Case 3: `B_n`, `B_{4j+1}`, `B₃`, `B₄` spin Pfaffians (`ExampleSpinBn`)
#print axioms CharTwo.Spin.typeB_spin_multiset_characterization
#print axioms CharTwo.Spin.matchingToPartB
#print axioms CharTwo.Spin.typeB_spin_partSet_card
#print axioms CharTwo.Spin.typeB_partPoly_eq_pfaffian
#print axioms CharTwo.Spin.typeB_pfaffian_cocycle
#print axioms CharTwo.Spin.typeB_pfaffian_U_invariant
#print axioms CharTwo.Spin.typeB_pfaffian_cascadeEval
#print axioms CharTwo.Spin.typeB_4j1_spin_cocycle
#print axioms CharTwo.Spin.typeB3_spin_explicit
#print axioms CharTwo.Spin.typeB4_spin_explicit

-- 8. Case 4: `E₇` 45-term cubic, 56 Weyl translates, Atamanova–Luzgarev `E₈` (`ExampleSpinE7Cubic`)
#print axioms CharTwo.Spin.typeE7_isSimplyLaced
#print axioms CharTwo.Spin.typeE7_omega7_isSelfDualMinuscule
#print axioms CharTwo.Spin.typeE7_cascadeSupport_eq
#print axioms CharTwo.Spin.e7_minPartSet_card_45
#print axioms CharTwo.Spin.e7_perp_D6_five_pairs
#print axioms CharTwo.Spin.e7_cubic_cocycle
#print axioms CharTwo.Spin.weylTranslate_cocycle
#print axioms CharTwo.Spin.e7_signedTriples_base
#print axioms CharTwo.Spin.e7_56_weyl_translates
#print axioms CharTwo.Spin.e8_atamanova_luzgarev_matching
