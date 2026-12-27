import Rev59.Statements

/-!
# Consolidated `#print axioms` audit for `Rev59` (both `v1.0.1` release map and verified overlay)

Every declaration audited here must depend strictly on `{propext, Classical.choice, Quot.sound}`.
-/

-- === Public v1.0.1 Release Map (Rev59.Release) ===
#print axioms Rev59.Release.theoremA_base_arbitrary_field
#print axioms Rev59.Release.theoremA_strong_F_regular_algClosed
#print axioms Rev59.Release.theoremA_natural
#print axioms Rev59.Release.theorem7_6_relative_arbitrary_field
#print axioms Rev59.Release.theoremB_core_algClosed
#print axioms Rev59.Release.theoremA_core_arbitrary_field
#print axioms Rev59.Release.theoremA_splitting_unique
#print axioms Rev59.Release.theoremA_splitting_perfect
#print axioms Rev59.Release.theoremA_splitting_of_galois_perfect_model
#print axioms Rev59.Release.theoremA_splitting_of_rational_open_pair
#print axioms Rev59.Release.theorem7_6_constantRees_of_splitting
#print axioms Rev59.Release.theoremA_central_isogeny
#print axioms Rev59.Release.theoremA_levi_compat_conditional
#print axioms Rev59.Release.theoremA_levi_surj_conditional
#print axioms Rev59.Release.theoremC_ambient_homeo
#print axioms Rev59.Release.theoremC_restriction_conditional
#print axioms Rev59.Release.theoremC_orbit_symbols_conditional
#print axioms Rev59.Release.prop7_1_full_face_canonical
#print axioms Rev59.Release.cor9_4_full_involution_generic_reduced
#print axioms Rev59.Release.theoremD_point_correspondence
#print axioms Rev59.Release.theoremD_unconditional_core
#print axioms Rev59.Release.theoremD_seven_way_conditional
#print axioms Rev59.Release.theoremD_rank1_witnesses
#print axioms Rev59.Release.sec11_poincare_SL3
#print axioms Rev59.Release.sec11_poincare_SL4_conditional
#print axioms Rev59.Release.prop11_8_parabolic_v101

-- === Verified Private Overlay Map (Rev59.Overlay) ===
#print axioms Rev59.Overlay.theoremA_levi_splitting_compat_field
#print axioms Rev59.Overlay.theoremA_levi_splitting_compat_perfect
#print axioms Rev59.Overlay.theoremA_levi_highest_surjective
#print axioms Rev59.Overlay.theoremA_levi_surjective_field_of_good
#print axioms Rev59.Overlay.theoremA_automatic_grading_arbitrary_field
#print axioms Rev59.Overlay.theoremA_levi_factorization_perfect
#print axioms Rev59.Overlay.theoremA_levi_factorization_field_of_good
#print axioms Rev59.Overlay.theoremB_levi_good_kernel_of_good
#print axioms Rev59.Overlay.lem5_2_ext_stalks
#print axioms Rev59.Overlay.prop6_1_corrected_curve
#print axioms Rev59.Overlay.lem6_3_rigidity
#print axioms Rev59.Overlay.prop7_1_finite_index_face
#print axioms Rev59.Overlay.cor9_4_normal_locus_full_involution
#print axioms Rev59.Overlay.theoremC_nilpotent_orbit_closure_and_poincare
#print axioms Rev59.Overlay.theoremD_all_orbit_line_integration
#print axioms Rev59.Overlay.theoremD_upgraded_unconditional_core
#print axioms Rev59.Overlay.sec11_explicit_SL4
#print axioms Rev59.Overlay.sec11_explicit_abstract_G2
#print axioms Rev59.Overlay.prop11_8_parabolic_all_types
#print axioms Rev59.Overlay.prop11_8_firstExt_all_types

-- === Additional Key Overlay Endpoints ===
#print axioms CharTwo.AstraSprint.GeometricLevi.splitting
#print axioms CharTwo.AstraSprint.GeometricLevi.splitting_perfect
#print axioms CharTwo.AstraSprint.Levi.expPoint_levi
#print axioms CharTwo.Hexagon.Shift52.corrected_square
#print axioms CharTwo.AstraSprint.proposition_6_1_of_lifts
#print axioms CharTwo.AstraSprint.reduced_central_iff
#print axioms CharTwo.AstraSprint.FaceRegular.filtered_properties
#print axioms CharTwo.AstraSprint.FaceRegular.filtered_canonical
#print axioms CharTwo.AstraSprint.Lines.expPoint_unique_on_dense_orbit
#print axioms CharTwo.AstraSprint.Lines.expPoint_unique_of_arcs_and_frob_regular
#print axioms CharTwo.AstraSprint.TheoremD.single_point_iff
#print axioms CharTwo.AstraSprint.TheoremD.good_of_defect_zero
#print axioms CharTwo.AstraSprint.TheoremD.cascadeCorootsMod2Indep_iff_dominantRationalSymm
#print axioms CharTwo.AstraSprint.TheoremD.cascadeCorootsMod2Indep_iff_dominantRational_both
#print axioms CharTwo.AstraSprint.ZeroT.extend_T
#print axioms CharTwo.AstraSprint.ZeroT.general_extension
#print axioms CharTwo.AstraSprint.SL4.explicit_g2Lie
#print axioms CharTwo.AstraSprint.SL4.lieIsoPsl4_of_G2
