import Extension2C.PoincareAlgebra
import Extension2C.PoincareOrbits
import Extension2C.ParabolicSubalgebra
import Extension2C.ParabolicNonzeroWeights
import Extension2C.ParabolicWeylLift

/-!
# Umbrella Module & Unified Axiom Audit (`Extension2C.All`)

Imports all 5 modules of the characteristic-two Lean 2C formalization covering the two new
results in the pinned 56-page manuscript (`inputs/cohomology.tex`, SHA-256
`5fa13239ea6aad92a7682b0e13d69bda7e01d5aa53753ee1f4317eb0760f32ac`):

1. `Extension2C.PoincareAlgebra`: formal power series and graded Hilbert series machinery,
   degree-`d` free-basis presentations, numerator polynomial `h(t) ∈ ℕ[t]`, palindromic
   transfer across rescaling (`palindromic_transfer`), perfect multiplication pairing
   (`perfect_pairing_of_pairingAt`), degree/evaluation-at-1 asymptotics
   (`eval_one_eq_field_degree_mul_coneDegree`), and Castelnuovo–Mumford regularity
   (`regularity_of_canonical`).
2. `Extension2C.PoincareOrbits`: Section 11.1 (`Poincaré series`, TeX L3170–3213) —
   unconditional canonical shift for filtered faces (`filtered_face_degree_canonical_unconditional`),
   `Untwist`-aligned orbit-closure Poincaré series reduction (`poincare_orbit_closure`,
   `poincare_orbit_closure_eval_one_of_field_degree`), completely unconditional full-nullcone
   theorem (`poincare_full_nullcone` including socle degree `D`, regularity `0`, `Even d.D`,
   and instantiability witness `full_nullcone_orbit_split`), and concrete examples:
   `SL₃` (unconditional `1 + 4s + s²`, `deg = 6`), `SL₄` (unconditional degree-8 palindromic
   template + Category B explicit `1 + 13s + 28s² + 13s³ + s⁴`, `deg = 28` from `dim H² = 21,
   dim H⁴ = 168`), concrete `g₂` restricted Lie algebra (`poincare_g2RLie_concrete`), and
   abstract reductive `G` of type `G₂` (`poincare_SL4_and_G2`, Category B under `LieIsoPsl4 G`).
3. `Extension2C.ParabolicSubalgebra`: standard parabolic/Levi closed root subsets (`parabolicRoots`,
   `leviRoots`), restricted Lie subalgebra models (`subLie`, `subModel`, `subD`),
   restriction maps (`resQ`, `resH`), finite-type subgroup `FirstExt` bridge
   (`subgroup_pullExt_bridge`), weight grading & toral homotopy (`toralHomotopy`,
   `Hqw_eq_bot_of_not_two_mul`), unconditional weight-0 parabolic-to-Levi reduction
   (`resH_parabolic_to_levi_weight_zero_bijective`, `surj_parabolic_weight_zero_iff_levi`),
   unconditional `q = 0` surjectivity (`resH_surj_degree_zero`), and unconditional
   weight-0 degree-1/degree-2 Borel vanishing (`Hqw_one_zero_eq_bot`, `Hqw_borel_two_zero_eq_bot`).
4. `Extension2C.ParabolicNonzeroWeights`: Proposition 11.8 (`prop:parabolic`, TeX L3475–3532)
   root-system geometry and char-2 bracket structure (`pair_eq_zero_of_add_eq_two_mul`,
   `bracketCoeff_ne_zero_of_perp_sum_mem`, `bracketCoeff_eq_zero_of_perp_sum_mem`,
   `distinct_pairs_bridge`), unconditional `q = 1` surjectivity (`resH_surj_degree_one`),
   coboundary vanishing at nonzero degree-2 weights (`coboundary_two_eq_zero_of_two_mul_ne_zero`),
   Paragraph 3 vanishing when `2λ ∈ Φ` (`Hqw_two_eq_bot_of_two_mul_mem_signedRoots`),
   Paragraph 5 pair-coupling (`cycle_two_mixed_coupled`), and exact unweighted `mixedSum`
   characterization under `ChevalleyNormalized` (`mixedSum_cycle_of_chevalley_and_witness`).
5. `Extension2C.ParabolicWeylLift`: Paragraph 4 dominant-chamber Weyl lift
   (`exists_weyl_dominant`, `principalMinor_left_simple_n`, `dominant_weyl_stabilizer_minor_ne_zero`,
   `exists_mixed_cycle_full`), unconditional Category A degree-2 nonzero-weight surjectivity and
   explicit basis (`resH_surj_degree_two_nonzero_weight`,
   `parabolic_degree_two_nonzero_weight_basis_unconditional`), Chevalley-normalized unweighted
   basis (`parabolic_degree_two_nonzero_weight_basis_chevalley`), combined low-degree parabolic
   restriction theorem (`parabolic_restriction_surjective_low_degrees`, covering `q = 0, 1`,
   `q = 2` nonzero weights, exact Levi weight-0 equivalence, `B^-` full `q ≤ 2`, and `G` all `q`),
   group-level `FirstExt` bridge (`parabolic_firstExt_surjective_low_degrees`), and Category B
   wiring to Levi good-filtration/highest-weight surjectivity
   (`parabolic_firstExt_surjective_of_levi_good_and_highest`).

Below, the unified `#print axioms` audit strictly separates:
- **Category A (Unconditional Endpoints)**
- **Category B (Compiled Reductions Under Explicit Mathematical Hypotheses)**
-/

namespace CharTwo.Extension2C.All
noncomputable section

abbrev poincareFullNullcone :=
  @CharTwo.Extension2C.PoincareOrbits.poincare_full_nullcone

abbrev poincareOrbitClosure :=
  @CharTwo.Extension2C.PoincareOrbits.poincare_orbit_closure

abbrev parabolicRestrictionLowDegrees :=
  @CharTwo.Extension2C.ParabolicWeylLift.parabolic_restriction_surjective_low_degrees

abbrev parabolicDegreeTwoBasisUnconditional :=
  @CharTwo.Extension2C.ParabolicWeylLift.parabolic_degree_two_nonzero_weight_basis_unconditional

abbrev parabolicDegreeTwoBasisChevalley :=
  @CharTwo.Extension2C.ParabolicWeylLift.parabolic_degree_two_nonzero_weight_basis_chevalley

abbrev parabolicFirstExtLowDegrees :=
  @CharTwo.Extension2C.ParabolicWeylLift.parabolic_firstExt_surjective_low_degrees

abbrev parabolicFirstExtOfLeviGood :=
  @CharTwo.Extension2C.ParabolicWeylLift.parabolic_firstExt_surjective_of_levi_good_and_highest

end
end CharTwo.Extension2C.All

/-! ## Unified `#print axioms` Audit — Category A: Unconditional Endpoints -/

-- Module 1: `Extension2C.PoincareAlgebra`
#print axioms CharTwo.Extension2C.PoincareAlgebra.FreeBasis.hilbSeries_eq_numPoly_mul_geomPow
#print axioms CharTwo.Extension2C.PoincareAlgebra.FreeBasis.hilbSeries_mul_denom
#print axioms CharTwo.Extension2C.PoincareAlgebra.FreeBasis.numPoly_coeff_eq_quotient_finrank
#print axioms CharTwo.Extension2C.PoincareAlgebra.palindromic_transfer
#print axioms CharTwo.Extension2C.PoincareAlgebra.perfect_pairing_of_pairingAt
#print axioms CharTwo.Extension2C.PoincareAlgebra.poincare_of_rescaled_presentation
#print axioms CharTwo.Extension2C.PoincareAlgebra.exists_square_system_of_orbit_sandwich
#print axioms CharTwo.Extension2C.PoincareAlgebra.hasConeDegree_eq_frac_finrank
#print axioms CharTwo.Extension2C.PoincareAlgebra.eval_one_eq_field_degree_mul_coneDegree
#print axioms CharTwo.Extension2C.PoincareAlgebra.regularity_of_canonical

-- Module 2: `Extension2C.PoincareOrbits` (Category A unconditional endpoints)
#print axioms CharTwo.Extension2C.PoincareOrbits.hilbSeries_faceDegreeGrading
#print axioms CharTwo.Extension2C.PoincareOrbits.faceCartan_rescaled_presentation
#print axioms CharTwo.Extension2C.PoincareOrbits.filtered_face_rescaled_presentation
#print axioms CharTwo.Extension2C.PoincareOrbits.filtered_face_degree_canonical_unconditional
#print axioms CharTwo.Extension2C.PoincareOrbits.hilbSeries_untwist
#print axioms CharTwo.Extension2C.PoincareOrbits.standardGraded_cone
#print axioms CharTwo.Extension2C.PoincareOrbits.finrank_Hq_eq_sum_nabla
#print axioms CharTwo.Extension2C.PoincareOrbits.hilbSeries_cup_eq_nabla_sum
#print axioms CharTwo.Extension2C.PoincareOrbits.even_D_reductive
#print axioms CharTwo.Extension2C.PoincareOrbits.poincare_full_nullcone
#print axioms CharTwo.Extension2C.PoincareOrbits.full_nullcone_orbit_split
#print axioms CharTwo.Extension2C.PoincareOrbits.poincare_SL3
#print axioms CharTwo.Extension2C.PoincareOrbits.SL4_even_and_low_degree_decomp
#print axioms CharTwo.Extension2C.PoincareOrbits.poincare_SL4_unconditional
#print axioms CharTwo.Extension2C.PoincareOrbits.poincare_g2RLie_concrete

-- Module 3: `Extension2C.ParabolicSubalgebra` (Category A unconditional endpoints)
#print axioms CharTwo.Extension2C.ParabolicSubalgebra.parabolicRoots_isClosedRootSet
#print axioms CharTwo.Extension2C.ParabolicSubalgebra.leviRoots_isClosedRootSet
#print axioms CharTwo.Extension2C.ParabolicSubalgebra.subD_hVar
#print axioms CharTwo.Extension2C.ParabolicSubalgebra.subD_cVar
#print axioms CharTwo.Extension2C.ParabolicSubalgebra.resQ_d
#print axioms CharTwo.Extension2C.ParabolicSubalgebra.subgroup_pullExt_bridge
#print axioms CharTwo.Extension2C.ParabolicSubalgebra.toralHomotopy
#print axioms CharTwo.Extension2C.ParabolicSubalgebra.Hqw_eq_bot_of_not_two_mul
#print axioms CharTwo.Extension2C.ParabolicSubalgebra.resH_parabolic_to_levi_weight_zero_bijective
#print axioms CharTwo.Extension2C.ParabolicSubalgebra.surj_parabolic_weight_zero_iff_levi
#print axioms CharTwo.Extension2C.ParabolicSubalgebra.resH_surj_degree_zero
#print axioms CharTwo.Extension2C.ParabolicSubalgebra.Hqw_one_zero_eq_bot
#print axioms CharTwo.Extension2C.ParabolicSubalgebra.Hqw_empty_two_zero_eq_bot
#print axioms CharTwo.Extension2C.ParabolicSubalgebra.Hqw_borel_two_zero_eq_bot

-- Module 4: `Extension2C.ParabolicNonzeroWeights` (Category A unconditional endpoints)
#print axioms CharTwo.Extension2C.ParabolicNonzeroWeights.pair_eq_zero_of_add_eq_two_mul
#print axioms CharTwo.Extension2C.ParabolicNonzeroWeights.bracketCoeff_ne_zero_of_perp_sum_mem
#print axioms CharTwo.Extension2C.ParabolicNonzeroWeights.bracketCoeff_eq_zero_of_perp_sum_mem
#print axioms CharTwo.Extension2C.ParabolicNonzeroWeights.distinct_pairs_bridge
#print axioms CharTwo.Extension2C.ParabolicNonzeroWeights.resH_surj_degree_one
#print axioms CharTwo.Extension2C.ParabolicNonzeroWeights.coboundary_two_eq_zero_of_two_mul_ne_zero
#print axioms CharTwo.Extension2C.ParabolicNonzeroWeights.cls_eq_iff_val_eq_of_deg_two_ne_zero
#print axioms CharTwo.Extension2C.ParabolicNonzeroWeights.cycle_two_decomp
#print axioms CharTwo.Extension2C.ParabolicNonzeroWeights.cycle_two_mixed_eq_zero_of_two_mul_mem_signedRoots
#print axioms CharTwo.Extension2C.ParabolicNonzeroWeights.Hqw_two_eq_bot_of_two_mul_mem_signedRoots
#print axioms CharTwo.Extension2C.ParabolicNonzeroWeights.cycle_two_mixed_coupled
#print axioms CharTwo.Extension2C.ParabolicNonzeroWeights.cycle_two_mixed_zero_of_one_zero
#print axioms CharTwo.Extension2C.ParabolicNonzeroWeights.cycle_two_decomp_of_mixed_witness

-- Module 5: `Extension2C.ParabolicWeylLift` (Category A unconditional endpoints)
#print axioms CharTwo.Extension2C.ParabolicWeylLift.exists_weyl_dominant
#print axioms CharTwo.Extension2C.ParabolicWeylLift.principalMinor_left_simple_n
#print axioms CharTwo.Extension2C.ParabolicWeylLift.dominant_weyl_stabilizer_minor_ne_zero
#print axioms CharTwo.Extension2C.ParabolicWeylLift.exists_mixed_cycle_full
#print axioms CharTwo.Extension2C.ParabolicWeylLift.resH_surj_degree_two_nonzero_weight
#print axioms CharTwo.Extension2C.ParabolicWeylLift.parabolic_degree_two_nonzero_weight_basis_unconditional
#print axioms CharTwo.Extension2C.ParabolicWeylLift.parabolic_restriction_surjective_low_degrees

/-! ## Unified `#print axioms` Audit — Category B: Explicit-Hypothesis Reductions -/

-- Orbit-closure reductions (conditioned on abstract `(S, R, ι, A)` / field degree)
#print axioms CharTwo.Extension2C.PoincareOrbits.poincare_orbit_closure
#print axioms CharTwo.Extension2C.PoincareOrbits.poincare_orbit_closure_eval_one_of_field_degree
-- Explicit `SL₄` / abstract `G₂` polynomials (conditioned on low-degree Weyl dims / `LieIsoPsl4 G`)
#print axioms CharTwo.Extension2C.PoincareOrbits.poincare_SL4_explicit
#print axioms CharTwo.Extension2C.PoincareOrbits.poincare_SL4_and_G2
-- Unweighted `mixedSum` basis (conditioned on `ChevalleyNormalized p h`)
#print axioms CharTwo.Extension2C.ParabolicNonzeroWeights.cycle_two_mixed_eq_const_mul_mixedSum
#print axioms CharTwo.Extension2C.ParabolicNonzeroWeights.mixedSum_cycle_of_chevalley_and_witness
#print axioms CharTwo.Extension2C.ParabolicWeylLift.parabolic_degree_two_nonzero_weight_basis_chevalley
-- Group-level `FirstExt` parabolic bridge & Levi Donkin–Mathieu reduction
#print axioms CharTwo.Extension2C.ParabolicWeylLift.parabolic_firstExt_surjective_low_degrees
#print axioms CharTwo.Extension2C.ParabolicWeylLift.parabolic_firstExt_surjective_of_levi_good_and_highest
