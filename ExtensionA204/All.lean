import Extension.All
import ExtensionA204.ConcreteExamples
import ExtensionA204.ChowObstruction
import ExtensionA204.SplittingUpgrades
import ExtensionA204.FaceAndDoubleRees
import ExtensionA204.OrbitAndOrdinary
import ExtensionA204.IntegrationDischarge

/-!
# Umbrella Reconciliation & Audit Module (`ExtensionA204.All`)

Imports all 15 preserved Phase 2B modules (`Extension.All`) alongside all 6 new
`a204c0d0`-reconciled and bridge-discharged modules under `ExtensionA204/`:
1. `ExtensionA204.ConcreteExamples`: `ex:nonsplit` (`SL_m`, `m ≥ 4`), `cor:minimal`
   (power-of-two scalar relation cutoff & independence for `GL_n` and `Sp_{2n}`),
   and `eq:middle` (`SL_{2s}` middle-minor product identity).
2. `ExtensionA204.ChowObstruction`: concrete 6th criterion (`AbstractVarietyIso`,
   `StableAbstractVarietyIso`, `A1Contractible`, `cone_a1Contractible`), unconditional
   stable non-isomorphism for `PGL₂` across all affine cylinders `× 𝔸ʲ`, and `lem:chow`
   (smooth threefold `D`, geometric `𝔸³`, no odd-degree point at infinity, explicit
   Cayley–Dickson split octonions `K ⊕ Kj`, involutory `G₂` shears `g_s`, and
   scheme-theoretic origin transversality).
3. `ExtensionA204.SplittingUpgrades`: strengthened `lem:rigid` (`η`-weights restricted
   to `0, -2`), arbitrary/perfect-field Levi compatibility, Levi chamber extension &
   self-duality, Levi surjectivity equivalences / order-filtration strictness /
   arbitrary-field descent / reduction under `LeviGoodRestriction` + `LeviHighestSurjective`,
   and concrete `K`-rational open-orbit pair descent (`cor:field`).
4. `ExtensionA204.FaceAndDoubleRees`: unconditional `cartanFace_degree_canonical`
   for EVERY opposition-stable face `J` (discharging `hbound`), concrete instantiation
   of `prop:double` for `Z = I` on `G`'s actual representation-theoretic height filtration
   `d.W` (including target identification `extHeightFiltration_onTarget_eq_tateW`),
   discharge of `hJ_hom` for dilation-stable ideals, and unconditional generic
   reducedness of the ordinary tangent cone of `G.Involutions` (`cor:normalcone`, `Z = I`).
5. `ExtensionA204.OrbitAndOrdinary`: new `lem:hull` highest-vector lifting across
   good-filtration kernels and discharge of `HaboushPowerLift` from `GoodKer`,
   `cor:interval` root-system middle-root invariance & dimension additivity,
   `eq:canonical-orbit` root-system & exponent arithmetic, `cor:ordinary` mod-2 lattice
   criterion, `cor:picard` canonical torus-character identity, and abstract `cor:generators`
   monoid-graded lifting (given `hmul_surj`).
6. `ExtensionA204.IntegrationDischarge`: unconditional discharges `(3) ⇒ (4)`,
   symmetric `(1) ⇒ (4)`, concrete `(5) ⇒ (4)` (real `d.GoodFiltration`), root-datum
   equivalence `(4) ↔ (Y⁻ = ℤ K^∨)` + exclusions, non-opaque 7-way Theorem D
   (`thm_exponential_six_way`) superseding `ExponentialFiveWayBridge`, and
   unconditional full 7-way verifications on `SL₂` (all hold) and `PGL₂` (all fail).

Below, the unified `#print axioms` audit explicitly separates:
- **Category A (Unconditional Endpoints)**: zero external-theorem bridges or opaque `Prop`s.
- **Category B (Compiled Reductions Under Explicit Mathematical Hypotheses)**: zero opaque `Prop`s,
  each conditioned solely on clearly named textbook / global geometric inputs.
-/

namespace CharTwo.ExtensionA204.All
noncomputable section

-- Cleanly re-export the umbrella entrypoints for downstream inspection.
abbrev unconditionalExponentialCore :=
  @CharTwo.ExtensionA204.IntegrationDischarge.thm_exponential_unconditional_core

abbrev sixWayExponentialReduction :=
  @CharTwo.ExtensionA204.IntegrationDischarge.thm_exponential_six_way

end
end CharTwo.ExtensionA204.All

/-! ## Unified `#print axioms` Audit — Category A: Unconditional Endpoints -/

-- Module 1: `ExtensionA204.ConcreteExamples` (`ex:nonsplit`, `cor:minimal`, `eq:middle`)
#print axioms CharTwo.ExtensionA204.ConcreteExamples.minor2_ne_zero
#print axioms CharTwo.ExtensionA204.ConcreteExamples.minor2_upper_fixed
#print axioms CharTwo.ExtensionA204.ConcreteExamples.slAct_E21_f0
#print axioms CharTwo.ExtensionA204.ConcreteExamples.ex_nonsplit_sl_m
#print axioms CharTwo.ExtensionA204.ConcreteExamples.ex_nonsplit_sl_m_infinite
#print axioms CharTwo.ExtensionA204.ConcreteExamples.ex_nonsplit_sl_m_torus_weight
#print axioms CharTwo.ExtensionA204.ConcreteExamples.no_equivariant_retraction_sl_m
#print axioms CharTwo.ExtensionA204.ConcreteExamples.E21_deriv_f0_eq_minor2
#print axioms CharTwo.ExtensionA204.ConcreteExamples.ex_nonsplit_lie_char2
#print axioms CharTwo.ExtensionA204.ConcreteExamples.lucas_binary_reduction
#print axioms CharTwo.ExtensionA204.ConcreteExamples.cutoff_inclusion_exclusion
#print axioms CharTwo.ExtensionA204.ConcreteExamples.cutoff_in_ideal
#print axioms CharTwo.ExtensionA204.ConcreteExamples.minimal_scalar_relations_reduction
#print axioms CharTwo.ExtensionA204.ConcreteExamples.minimal_power_of_two_necessity
#print axioms CharTwo.ExtensionA204.ConcreteExamples.gl_n_minimal_scalar_independent
#print axioms CharTwo.ExtensionA204.ConcreteExamples.sp_2n_minimal_scalar_independent
#print axioms CharTwo.ExtensionA204.ConcreteExamples.grassmann_duality_char2
#print axioms CharTwo.ExtensionA204.ConcreteExamples.sl2s_middle_minor_mul

-- Module 2: `ExtensionA204.ChowObstruction` (6th criterion, `PGL₂` stable obstruction, `lem:chow`)
#print axioms CharTwo.ExtensionA204.ChowObstruction.abstractVarietyIso_implies_stable
#print axioms CharTwo.ExtensionA204.ChowObstruction.a1Contractible_of_retract
#print axioms CharTwo.ExtensionA204.ChowObstruction.a1Contractible_of_mvPolynomial
#print axioms CharTwo.ExtensionA204.ChowObstruction.cone_a1Contractible
#print axioms CharTwo.ExtensionA204.ChowObstruction.stableAbstractVarietyIso_implies_a1Contractible
#print axioms CharTwo.ExtensionA204.ChowObstruction.abstractVarietyIso_implies_a1Contractible
#print axioms CharTwo.ExtensionA204.ChowObstruction.nonPrincipal_invertible_extends_to_mvPolynomial
#print axioms CharTwo.ExtensionA204.ChowObstruction.pgl2_not_stableRingIso
#print axioms CharTwo.ExtensionA204.ChowObstruction.pgl2_not_stableAbstractVarietyIso
#print axioms CharTwo.ExtensionA204.ChowObstruction.ratFunc2_purelyInsepQuadFormAniso
#print axioms CharTwo.ExtensionA204.ChowObstruction.chowPoly_pderiv_zero
#print axioms CharTwo.ExtensionA204.ChowObstruction.chowThreefold_iso_A3_of_roots
#print axioms CharTwo.ExtensionA204.ChowObstruction.chowThreefold_geom_iso_A3
#print axioms CharTwo.ExtensionA204.ChowObstruction.chowThreefold_infinity_no_odd_degree_point
#print axioms CharTwo.ExtensionA204.ChowObstruction.octShear_involutive
#print axioms CharTwo.ExtensionA204.ChowObstruction.octShear_trace
#print axioms CharTwo.ExtensionA204.ChowObstruction.octShear_norm
#print axioms CharTwo.ExtensionA204.ChowObstruction.octTraceZero_polar_radical
#print axioms CharTwo.ExtensionA204.ChowObstruction.octTraceZero_finrank
#print axioms CharTwo.ExtensionA204.ChowObstruction.octMul_norm
#print axioms CharTwo.ExtensionA204.ChowObstruction.octMul_quadratic
#print axioms CharTwo.ExtensionA204.ChowObstruction.octMul_left_alt
#print axioms CharTwo.ExtensionA204.ChowObstruction.octMul_right_alt
#print axioms CharTwo.ExtensionA204.ChowObstruction.octShear_mul
#print axioms CharTwo.ExtensionA204.ChowObstruction.octShear_transversal_points
#print axioms CharTwo.ExtensionA204.ChowObstruction.chowThreefold_origin_pullback_eq_maxIdeal
#print axioms CharTwo.ExtensionA204.ChowObstruction.chowThreefold_mod_pullback_equiv

-- Module 3: `ExtensionA204.SplittingUpgrades` (Unconditional endpoints)
#print axioms CharTwo.ExtensionA204.SplittingUpgrades.fixed_by_JX_etaComponent
#print axioms CharTwo.ExtensionA204.SplittingUpgrades.fixed_by_JX_pos_eta_zero
#print axioms CharTwo.ExtensionA204.SplittingUpgrades.lem_rigid_weights_zero_or_neg2
#print axioms CharTwo.ExtensionA204.SplittingUpgrades.lem_rigid_eta_weights_subset
#print axioms CharTwo.ExtensionA204.SplittingUpgrades.lem_rigid_eq_sum_zero_neg2
#print axioms CharTwo.ExtensionA204.SplittingUpgrades.splitting_commutes_levi_general
#print axioms CharTwo.ExtensionA204.SplittingUpgrades.splitting_commutes_levi_perfect
#print axioms CharTwo.ExtensionA204.SplittingUpgrades.levi_chamber_extension_selfDual
#print axioms CharTwo.ExtensionA204.SplittingUpgrades.levi_surj_ext_iff_tate
#print axioms CharTwo.ExtensionA204.SplittingUpgrades.levi_pullExt_graded_surj
#print axioms CharTwo.ExtensionA204.SplittingUpgrades.levi_pullT_strict_of_surj
#print axioms CharTwo.ExtensionA204.SplittingUpgrades.levi_surj_descend_field
#print axioms CharTwo.ExtensionA204.SplittingUpgrades.existsUnique_splitting_of_rational_pair
#print axioms CharTwo.ExtensionA204.SplittingUpgrades.existsUnique_splitting_of_rational_open_pair
#print axioms CharTwo.ExtensionA204.SplittingUpgrades.constantReesEquiv_of_rational_open_pair

-- Module 4: `ExtensionA204.FaceAndDoubleRees` (All unconditional discharges)
#print axioms CharTwo.ExtensionA204.FaceAndDoubleRees.cartanFace_degree_canonical_unconditional
#print axioms CharTwo.ExtensionA204.FaceAndDoubleRees.extHeightFiltration
#print axioms CharTwo.ExtensionA204.FaceAndDoubleRees.extHeightFiltration_zero
#print axioms CharTwo.ExtensionA204.FaceAndDoubleRees.extHeightFiltration_onTarget_eq_tateW
#print axioms CharTwo.ExtensionA204.FaceAndDoubleRees.prop_double_equiv
#print axioms CharTwo.ExtensionA204.FaceAndDoubleRees.prop_double_free
#print axioms CharTwo.ExtensionA204.FaceAndDoubleRees.prop_double_bifiltration
#print axioms CharTwo.ExtensionA204.FaceAndDoubleRees.prop_double_row
#print axioms CharTwo.ExtensionA204.FaceAndDoubleRees.isDilationStable_iff_isHomogeneous
#print axioms CharTwo.ExtensionA204.FaceAndDoubleRees.homogeneous_of_dilationStable
#print axioms CharTwo.ExtensionA204.FaceAndDoubleRees.orbitClosureIdeal_dilationStable_of_scaling
#print axioms CharTwo.ExtensionA204.FaceAndDoubleRees.radical_dilationStable_of_G_stable_scaling
#print axioms CharTwo.ExtensionA204.FaceAndDoubleRees.cascade_orbitClosureIdeal_dilationStable
#print axioms CharTwo.ExtensionA204.FaceAndDoubleRees.FZ_eq_inter_nZ_pow_of_dilationStable
#print axioms CharTwo.ExtensionA204.FaceAndDoubleRees.grFZEquivAZ₀_of_dilationStable
#print axioms CharTwo.ExtensionA204.FaceAndDoubleRees.constantReesZEquiv_of_dilationStable
#print axioms CharTwo.ExtensionA204.FaceAndDoubleRees.tangentConeZ_nilpotent_sq_zero_of_dilationStable
#print axioms CharTwo.ExtensionA204.FaceAndDoubleRees.grAdicToCone_comp_grIncl
#print axioms CharTwo.ExtensionA204.FaceAndDoubleRees.cor_normalcone_involution_generically_reduced

-- Module 5: `ExtensionA204.OrbitAndOrdinary` (Unconditional endpoints)
#print axioms CharTwo.ExtensionA204.OrbitAndOrdinary.good_extension_splits_of_height_le
#print axioms CharTwo.ExtensionA204.OrbitAndOrdinary.good_extension_splits_of_W_eq_top
#print axioms CharTwo.ExtensionA204.OrbitAndOrdinary.lem_hull_lift_highest_of_good_ker
#print axioms CharTwo.ExtensionA204.OrbitAndOrdinary.squares_in_range_of_ambient_surj
#print axioms CharTwo.ExtensionA204.OrbitAndOrdinary.haboushPowerLift_of_squares_and_good_ker
#print axioms CharTwo.ExtensionA204.OrbitAndOrdinary.prop_restriction_of_good_ker
#print axioms CharTwo.ExtensionA204.OrbitAndOrdinary.cor_interval_w_comp_u
#print axioms CharTwo.ExtensionA204.OrbitAndOrdinary.cor_interval_dim_add
#print axioms CharTwo.ExtensionA204.OrbitAndOrdinary.cor_interval_middle_root_pm
#print axioms CharTwo.ExtensionA204.OrbitAndOrdinary.deltaFace_eq_one_sub_w_rho
#print axioms CharTwo.ExtensionA204.OrbitAndOrdinary.deltaFace_mem_span_cascade
#print axioms CharTwo.ExtensionA204.OrbitAndOrdinary.canonical_orbit_exponent
#print axioms CharTwo.ExtensionA204.OrbitAndOrdinary.oneSubW_le_oneSubW0_iff_mod2
#print axioms CharTwo.ExtensionA204.OrbitAndOrdinary.oneSubWOppFace_le_oneSubW0_iff_mod2
#print axioms CharTwo.ExtensionA204.OrbitAndOrdinary.oneSubW_generated_by_dominant
#print axioms CharTwo.ExtensionA204.OrbitAndOrdinary.oneSubW_le_of_dominant_le
#print axioms CharTwo.ExtensionA204.OrbitAndOrdinary.cor_picard_canonical_character_ring
#print axioms CharTwo.ExtensionA204.OrbitAndOrdinary.cor_picard_canonical_character
#print axioms CharTwo.ExtensionA204.OrbitAndOrdinary.cor_generators_lift_filtration
#print axioms CharTwo.ExtensionA204.OrbitAndOrdinary.cor_generators_of_gr_degrees
#print axioms CharTwo.ExtensionA204.OrbitAndOrdinary.face_indecomposables_generate_and_finite
#print axioms CharTwo.ExtensionA204.OrbitAndOrdinary.cor_generators_monoid_graded

-- Module 6: `ExtensionA204.IntegrationDischarge` (Unconditional endpoints)
#print axioms CharTwo.ExtensionA204.IntegrationDischarge.no_root_add_cascade_eq_neg_cascade
#print axioms CharTwo.ExtensionA204.IntegrationDischarge.cascade_coroot_kernel_vector
#print axioms CharTwo.ExtensionA204.IntegrationDischarge.expActsTriviallyOnKerAd_implies_cascadeCorootsMod2Indep
#print axioms CharTwo.ExtensionA204.IntegrationDischarge.expIsVarietyIso_implies_dominantRationalSymm
#print axioms CharTwo.ExtensionA204.IntegrationDischarge.borel_orbit_open_of_detects
#print axioms CharTwo.ExtensionA204.IntegrationDischarge.dominantRationalSymm_implies_cascadeCorootsMod2Indep
#print axioms CharTwo.ExtensionA204.IntegrationDischarge.coneOrNormGoodFilt_implies_cascadeCorootsMod2Indep
#print axioms CharTwo.ExtensionA204.IntegrationDischarge.cascadeCorootsMod2Indep_iff_antiFixedCocharEqCascadeSpan
#print axioms CharTwo.ExtensionA204.IntegrationDischarge.cascadeCorootsMod2Indep_implies_noExtraLongNegatedRoot
#print axioms CharTwo.ExtensionA204.IntegrationDischarge.cascadeCorootsMod2Indep_excludes_adjacent_long_fixed
#print axioms CharTwo.ExtensionA204.IntegrationDischarge.cascadeCorootsMod2Indep_excludes_G2_long_A2
#print axioms CharTwo.ExtensionA204.IntegrationDischarge.expIsVarietyIso_implies_abstractVarietyIso
#print axioms CharTwo.ExtensionA204.IntegrationDischarge.thm_exponential_unconditional_core
#print axioms CharTwo.ExtensionA204.IntegrationDischarge.pgl2_not_cascadeCorootsMod2Indep
#print axioms CharTwo.ExtensionA204.IntegrationDischarge.pgl2_all_conditions_fail
#print axioms CharTwo.ExtensionA204.IntegrationDischarge.sl2_expIsVarietyIso
#print axioms CharTwo.ExtensionA204.IntegrationDischarge.sl2_coneOrNormHasGoodFiltration
#print axioms CharTwo.ExtensionA204.IntegrationDischarge.sl2_all_six_conditions_hold

/-! ## Unified `#print axioms` Audit — Category B: Compiled Reductions Under Explicit Mathematical Hypotheses -/

-- Explicit reduction for Levi surjectivity under `LeviGoodRestriction` (Donkin–Mathieu)
-- AND `LeviHighestSurjective` (surjectivity on `U_L`-fixed highest vectors)
#print axioms CharTwo.ExtensionA204.SplittingUpgrades.surj_of_goodFiltration_and_upperSurj
#print axioms CharTwo.ExtensionA204.SplittingUpgrades.levi_surjective_of_good_and_highest

-- Explicit non-opaque 7-way Theorem D reduction (2 concrete global inputs: `hAC_lift`, `hContraction`)
#print axioms CharTwo.ExtensionA204.IntegrationDischarge.thm_exponential_six_way
