import Extension.IntrinsicOrder
import Extension.ConstantRees
import Extension.RootWeights
import Extension.WeylInvolutions
import Extension.FaceData
import Extension.FaceCartan
import Extension.Rigidity
import Extension.FixedVector
import Extension.FixedVectorOrbit
import Extension.Splitting
import Extension.TangentAndRees
import Extension.OrbitGeometry
import Extension.Integration
import Extension.ReleaseReconciliation

/-!
# Umbrella Module and End-to-End Verification Audit (`Extension.All`)

This umbrella module imports all 14 Phase 2B verification modules under `Extension/`
(including `Extension.ReleaseReconciliation`, covering the additions and strengthenings
from the 18 December 2026 release `releases/2026-12-18/cohomology.tex`),
wires the unconditional Theorem A multiplicative splitting
(`Splitting.canonicalSplittingAlgClosed` and `Splitting.canonicalSplittingPerfect`) directly
into the topological and double-Rees constructions of `TangentAndRees`, and performs a
unified `#print axioms` audit across every major Phase 2B endpoint.
-/

namespace CharTwo.Extension.All
noncomputable section

open CharTwo CharTwo.AffineGroup
open CharTwo.Extension.IntrinsicOrder
open CharTwo.Extension.ConstantRees
open CharTwo.Extension.RootWeights
open CharTwo.Extension.WeylInvolutions
open CharTwo.Extension.FaceData
open CharTwo.Extension.FaceCartan
open CharTwo.Extension.Rigidity
open CharTwo.Extension.FixedVector
open CharTwo.Extension.FixedVectorOrbit
open CharTwo.Extension.Splitting
open CharTwo.Extension.TangentAndRees
open CharTwo.Extension.OrbitGeometry
open CharTwo.Extension.Integration
open CharTwo.Extension.ReleaseReconciliation

set_option autoImplicit false

section UnconditionalAlgClosed

variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K]
  [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
  {G : AffineGroup K A}

/-- **Unconditional universal homeomorphism `ψ : Spec k[I] ≃ₜ Spec k[N]`** (`thm:main` /
`prop:tangent`) over every algebraically closed characteristic-two field `K`. -/
def canonicalPsiSpec_algClosed (red : G.Reductive) :
    PrimeSpectrum G.Involutions ≃ₜ PrimeSpectrum G.Cone :=
  psiSpec red (canonicalSplittingAlgClosed red)

/-- **Unconditional `G(K)`-equivariance of `ψ : Spec k[I] ≃ₜ Spec k[N]`** over every
algebraically closed characteristic-two field `K`. -/
theorem canonicalPsiSpec_algClosed_equivariant (red : G.Reductive) (g : G.Point K)
    (p : PrimeSpectrum G.Involutions) :
    canonicalPsiSpec_algClosed red
        (PrimeSpectrum.comap ((G.involutionAction red.smooth).act g).toRingHom p) =
      PrimeSpectrum.comap ((G.coneAction red.smooth).act g).toRingHom
        (canonicalPsiSpec_algClosed red p) :=
  psiSpec_equivariant_action red (canonicalSplittingAlgClosed_spec red).equivariant g p

/-- **Unconditional double-Rees constancy (`prop:double`)** over every algebraically closed
characteristic-two field `K`. -/
def canonicalGroupDoubleReesEquiv_algClosed (red : G.Reductive)
    (H : HeightFiltration (firstExtNatGrading G)) :
    letI := H.heightReesPolyAlgebra
    letI := polyMapAlgebra (Polynomial K) H.heightRees
    letI := tateDoubleReesPolyPolyAlgebra (canonicalSplittingAlgClosed_spec red) H
    Polynomial H.heightRees ≃ₐ[Polynomial (Polynomial K)]
      tateDoubleRees (canonicalSplittingAlgClosed_spec red) H :=
  groupDoubleReesEquiv (canonicalSplittingAlgClosed_spec red) H

/-- **Unconditional freeness of the double Rees algebra over `K[z][t]` (`prop:double`)** over
every algebraically closed characteristic-two field `K`. -/
theorem canonicalGroupDoubleRees_free_algClosed (red : G.Reductive)
    (H : HeightFiltration (firstExtNatGrading G)) :
    letI := tateDoubleReesPolyPolyAlgebra (canonicalSplittingAlgClosed_spec red) H
    Module.Free (Polynomial (Polynomial K))
      (tateDoubleRees (canonicalSplittingAlgClosed_spec red) H) :=
  groupDoubleRees_free (canonicalSplittingAlgClosed_spec red) H

/-- **Unconditional bifiltration identification `gr_F(W_m) ≃ W_m` (`eq:bifiltration`)** over
every algebraically closed characteristic-two field `K`. -/
def canonicalGroupBifiltrationEquiv_algClosed (red : G.Reductive)
    (H : HeightFiltration (firstExtNatGrading G)) (m : ℕ) :
    H.grFHeight (canonicalSplittingAlgClosed red) m ≃ₗ[K] H.W m :=
  groupBifiltrationEquiv (φ := canonicalSplittingAlgClosed red) H m

/-- **Unconditional constant extended Rees theorem (`eq:constant`)** over every algebraically
closed characteristic-two field `K`. -/
def canonicalConstantReesEquiv_algClosed (red : G.Reductive) :
    letI := ConstantRees.polyExtAlgebra G
    Polynomial G.FirstExt ≃ₐ[Polynomial K] G.tateRees :=
  constantReesEquiv_algClosed red

end UnconditionalAlgClosed

section UnconditionalPerfect

variable {K A : Type} [Field K] [CharP K 2] [PerfectField K]
  [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
  {G : AffineGroup K A}

/-- **Unconditional universal homeomorphism `ψ : Spec k[I] ≃ₜ Spec k[N]`** over EVERY perfect
characteristic-two field `K` (including `𝔽₂`, `𝔽_{2^n}`, etc.). -/
def canonicalPsiSpec_perfect (red : G.Reductive) :
    PrimeSpectrum G.Involutions ≃ₜ PrimeSpectrum G.Cone :=
  psiSpec red (canonicalSplittingPerfect red)

/-- **Unconditional `G(K)`-equivariance of `ψ : Spec k[I] ≃ₜ Spec k[N]`** over EVERY perfect
characteristic-two field `K`. -/
theorem canonicalPsiSpec_perfect_equivariant (red : G.Reductive) (g : G.Point K)
    (p : PrimeSpectrum G.Involutions) :
    canonicalPsiSpec_perfect red
        (PrimeSpectrum.comap ((G.involutionAction red.smooth).act g).toRingHom p) =
      PrimeSpectrum.comap ((G.coneAction red.smooth).act g).toRingHom
        (canonicalPsiSpec_perfect red p) :=
  psiSpec_equivariant_action red (canonicalSplittingPerfect_spec red).equivariant g p

/-- **Unconditional double-Rees constancy (`prop:double`)** over EVERY perfect characteristic-two
field `K`. -/
def canonicalGroupDoubleReesEquiv_perfect (red : G.Reductive)
    (H : HeightFiltration (firstExtNatGrading G)) :
    letI := H.heightReesPolyAlgebra
    letI := polyMapAlgebra (Polynomial K) H.heightRees
    letI := tateDoubleReesPolyPolyAlgebra (canonicalSplittingPerfect_spec red) H
    Polynomial H.heightRees ≃ₐ[Polynomial (Polynomial K)]
      tateDoubleRees (canonicalSplittingPerfect_spec red) H :=
  groupDoubleReesEquiv (canonicalSplittingPerfect_spec red) H

/-- **Unconditional freeness of the double Rees algebra over `K[z][t]` (`prop:double`)** over
EVERY perfect characteristic-two field `K`. -/
theorem canonicalGroupDoubleRees_free_perfect (red : G.Reductive)
    (H : HeightFiltration (firstExtNatGrading G)) :
    letI := tateDoubleReesPolyPolyAlgebra (canonicalSplittingPerfect_spec red) H
    Module.Free (Polynomial (Polynomial K))
      (tateDoubleRees (canonicalSplittingPerfect_spec red) H) :=
  groupDoubleRees_free (canonicalSplittingPerfect_spec red) H

/-- **Unconditional constant extended Rees theorem (`eq:constant`)** over EVERY perfect
characteristic-two field `K`. -/
def canonicalConstantReesEquiv_perfect (red : G.Reductive) :
    letI := ConstantRees.polyExtAlgebra G
    Polynomial G.FirstExt ≃ₐ[Polynomial K] G.tateRees :=
  constantReesEquiv_perfect red

end UnconditionalPerfect

end
end CharTwo.Extension.All

/-! ## Unified `#print axioms` Audit Across All 14 Phase 2B Modules + `Extension.All` -/

-- Track 1: Intrinsic order, intrinsic extended Rees, and PGL₂ contrast
#print axioms CharTwo.Extension.IntrinsicOrder.mem_F_iff_evalT_mem_involutionMaximal_pow
#print axioms CharTwo.Extension.IntrinsicOrder.mem_orderAt_iff_tate_mem_pow
#print axioms CharTwo.Extension.IntrinsicOrder.tateReesEquivIntrinsicFirst
#print axioms CharTwo.Extension.IntrinsicOrder.tateReesEquivIntrinsicLie
#print axioms CharTwo.Extension.IntrinsicOrder.pgl2_quad_order_not_mem_aug_sq

-- Track 2: Strengthened Theorem A splitting, Rigidity, Fixed vector, Constant Rees, Compatibility, Descent
#print axioms CharTwo.Extension.ConstantRees.IsSplitting.constantReesEquiv
#print axioms CharTwo.Extension.ConstantRees.IsSplitting.descend
#print axioms CharTwo.Extension.RootWeights.correctedArc_at
#print axioms CharTwo.Extension.RootWeights.correctedArc_dilates
#print axioms CharTwo.Extension.RootWeights.correctedArc_tangent
#print axioms CharTwo.Extension.Rigidity.lem_rigid_at_n
#print axioms CharTwo.Extension.Rigidity.rigidity_at_n
#print axioms CharTwo.Extension.Rigidity.IsSplitting.unique
#print axioms CharTwo.Extension.FixedVectorOrbit.exists_z_conjugation_fixing_neg4
#print axioms CharTwo.Extension.FixedVectorOrbit.SStar_rsq
#print axioms CharTwo.Extension.FixedVectorOrbit.stabilizer_yStar_le_stabilizer_X
#print axioms CharTwo.Extension.Splitting.stabilizer_yStar_eq_stabilizer_X
#print axioms CharTwo.Extension.Splitting.existsUnique_splitting_algClosed
#print axioms CharTwo.Extension.Splitting.canonicalSplittingAlgClosed_orbit_formula
#print axioms CharTwo.Extension.Splitting.constantReesEquiv_algClosed
#print axioms CharTwo.Extension.Splitting.splitting_commutes_iso
#print axioms CharTwo.Extension.Splitting.pullT_mem_F_iff_of_centralIsogeny
#print axioms CharTwo.Extension.Splitting.splitting_commutes_centralIsogeny
#print axioms CharTwo.Extension.Splitting.splitting_commutes_centralIsogeny_general
#print axioms CharTwo.Extension.Splitting.splitting_commutes_levi
#print axioms CharTwo.Extension.Splitting.galois_invariant
#print axioms CharTwo.Extension.Splitting.galois_descend
#print axioms CharTwo.Extension.Splitting.existsUnique_splitting_perfect
#print axioms CharTwo.Extension.Splitting.constantReesEquiv_perfect
#print axioms CharTwo.Extension.Splitting.existsUnique_splitting_of_perfect_model
#print axioms CharTwo.Extension.Splitting.existsUnique_splitting_of_separable_perfect_model
#print axioms CharTwo.Extension.Splitting.existsUnique_splitting_of_split_basepoints

-- Track 3: Weyl involutions, Face data, Face Cartan, Orbit geometry, Tangent cone, Double Rees, Strong F-regularity
#print axioms CharTwo.Extension.WeylInvolutions.coroot_indep_iff_orbitPsi_ker_bot
#print axioms CharTwo.Extension.WeylInvolutions.coroot_indep_forces_long_in_cascade
#print axioms CharTwo.Extension.WeylInvolutions.defect_zero_no_adjacent_fixed_of_f_zero
#print axioms CharTwo.Extension.WeylInvolutions.smooth_lattice_dichotomy
#print axioms CharTwo.Extension.FaceData.face_codim_two_drop
#print axioms CharTwo.Extension.FaceData.reductive_weyl_reciprocity
#print axioms CharTwo.Extension.FaceCartan.cartanFace_height_canonical
#print axioms CharTwo.Extension.FaceCartan.cartanFace_degree_canonical
#print axioms CharTwo.Extension.FaceCartan.filtered_face_gorenstein
#print axioms CharTwo.Extension.FaceCartan.filtered_face_stronglyFRegular
#print axioms CharTwo.Extension.FaceCartan.filtered_rees_stronglyFRegular
#print axioms CharTwo.Extension.OrbitGeometry.prop_restriction
#print axioms CharTwo.Extension.OrbitGeometry.cor_faces_inclusion_and_inter
#print axioms CharTwo.Extension.OrbitGeometry.boundary_codim_ge_two
#print axioms CharTwo.Extension.OrbitGeometry.prop_degrees
#print axioms CharTwo.Extension.OrbitGeometry.prop_degrees_face
#print axioms CharTwo.Extension.OrbitGeometry.cor_squares
#print axioms CharTwo.Extension.OrbitGeometry.cor_translations_points
#print axioms CharTwo.Extension.OrbitGeometry.cor_translations_scheme
#print axioms CharTwo.Extension.OrbitGeometry.prop_pairs
#print axioms CharTwo.Extension.OrbitGeometry.cor_pairs_face_criterion
#print axioms CharTwo.Extension.OrbitGeometry.cor_square_index
#print axioms CharTwo.Extension.OrbitGeometry.cor_square_index_orbit_closures
#print axioms CharTwo.Extension.OrbitGeometry.cor_smooth
#print axioms CharTwo.Extension.TangentAndRees.psiSpec
#print axioms CharTwo.Extension.TangentAndRees.involution_tangentCone_nilpotent_sq_zero
#print axioms CharTwo.Extension.TangentAndRees.tangentConeZ_nilpotent_sq_zero
#print axioms CharTwo.Extension.TangentAndRees.groupDoubleReesEquiv
#print axioms CharTwo.Extension.TangentAndRees.cor_normalcone_generically_reduced
#print axioms CharTwo.Extension.TangentAndRees.cor_normalcone_dvr_at_generic_special_fiber
#print axioms CharTwo.Extension.TangentAndRees.cor_strong

-- Track 4: Integration of lines (`thm:exponential`)
#print axioms CharTwo.Extension.Integration.expEquiv
#print axioms CharTwo.Extension.Integration.expPoint_pullback_eq_splitting
#print axioms CharTwo.Extension.Integration.frob_line_exp
#print axioms CharTwo.Extension.Integration.frob_line_psi
#print axioms CharTwo.Extension.Integration.frobExpRingHom_comp_frobPsiRingHom
#print axioms CharTwo.Extension.Integration.expPoint_equivariant
#print axioms CharTwo.Extension.Integration.psiPoint_one
#print axioms CharTwo.Extension.Integration.expPoint_zero
#print axioms CharTwo.Extension.Integration.stabilizer_expPoint_eq
#print axioms CharTwo.Extension.Integration.expPoint_commutes_iso
#print axioms CharTwo.Extension.Integration.expPoint_commutes_centralIsogeny
#print axioms CharTwo.Extension.Integration.expPoint_commutes_levi
#print axioms CharTwo.Extension.Integration.expPoint_X_eq_yStar
#print axioms CharTwo.Extension.Integration.expPoint_line_X
#print axioms CharTwo.Extension.Integration.expPoint_line_X_add
#print axioms CharTwo.Extension.Integration.expPoint_line_injective
#print axioms CharTwo.Extension.Integration.lem_rigid_at_X
#print axioms CharTwo.Extension.Integration.expPoint_unique_on_open_orbit
#print axioms CharTwo.Extension.Integration.coroot_indep_cascade_sum_ne_zero_mod2
#print axioms CharTwo.Extension.Integration.coroot_indep_eta_not_even
#print axioms CharTwo.Extension.Integration.coroot_indep_no_long_weightNeg4
#print axioms CharTwo.Extension.Integration.matrix_one_add_det_one
#print axioms CharTwo.Extension.Integration.matrix_trace_zero_of_sq_zero
#print axioms CharTwo.Extension.Integration.matrix_one_add_symplectic
#print axioms CharTwo.Extension.Integration.matrix_one_add_commute_iff
#print axioms CharTwo.Extension.Integration.sl2_involutions_equiv_cone
#print axioms CharTwo.Extension.Integration.pgl2_involutions_not_iso_cone
#print axioms CharTwo.Extension.Integration.pgl2_condition3_fails
#print axioms CharTwo.Extension.Integration.expIsVarietyIso_implies_actsTrivially
#print axioms CharTwo.Extension.Integration.expIsVarietyIso_implies_dominantRational
#print axioms CharTwo.Extension.Integration.thm_exponential_four_way

-- Track 5: 18 December 2026 release additions & strengthenings (`Extension.ReleaseReconciliation`)
#print axioms CharTwo.Extension.ReleaseReconciliation.veryStronglyFRegular_implies_frobeniusSplit
#print axioms CharTwo.Extension.ReleaseReconciliation.cor_squares_fpure_iff_veryStronglyFRegular
#print axioms CharTwo.Extension.ReleaseReconciliation.reductive_weyl_reciprocity_sublattice
#print axioms CharTwo.Extension.ReleaseReconciliation.poly_growth_forces_a_zero
#print axioms CharTwo.Extension.ReleaseReconciliation.additive_fiber_translation_invariance
#print axioms CharTwo.Extension.ReleaseReconciliation.additive_fiber_vanishes_at_one
#print axioms CharTwo.Extension.ReleaseReconciliation.cor_translations_lie_cascade_span
#print axioms CharTwo.Extension.ReleaseReconciliation.cor_translations_sc_fixed_weights_mem
#print axioms CharTwo.Extension.ReleaseReconciliation.cascade_indep_no_diff_even
#print axioms CharTwo.Extension.ReleaseReconciliation.cone_normal_of_involutions_normal_and_iso
#print axioms CharTwo.Extension.ReleaseReconciliation.thm_exponential_five_way
#print axioms CharTwo.Extension.ReleaseReconciliation.prop_exceptional_purity_code_vanishing
#print axioms CharTwo.Extension.ReleaseReconciliation.prop_exceptional_purity_e7_dual_word_parity
#print axioms CharTwo.Extension.ReleaseReconciliation.thm_spin_purity_diff_odd
#print axioms CharTwo.Extension.ReleaseReconciliation.thm_spin_purity_diff_even
#print axioms CharTwo.Extension.ReleaseReconciliation.thm_reduced_sl_m_nonreduced

-- Unconditional umbrella instantiations in `Extension.All`
#print axioms CharTwo.Extension.All.canonicalPsiSpec_algClosed
#print axioms CharTwo.Extension.All.canonicalPsiSpec_algClosed_equivariant
#print axioms CharTwo.Extension.All.canonicalGroupDoubleReesEquiv_algClosed
#print axioms CharTwo.Extension.All.canonicalGroupDoubleRees_free_algClosed
#print axioms CharTwo.Extension.All.canonicalGroupBifiltrationEquiv_algClosed
#print axioms CharTwo.Extension.All.canonicalConstantReesEquiv_algClosed
#print axioms CharTwo.Extension.All.canonicalPsiSpec_perfect
#print axioms CharTwo.Extension.All.canonicalPsiSpec_perfect_equivariant
#print axioms CharTwo.Extension.All.canonicalGroupDoubleReesEquiv_perfect
#print axioms CharTwo.Extension.All.canonicalGroupDoubleRees_free_perfect
#print axioms CharTwo.Extension.All.canonicalConstantReesEquiv_perfect
