import LeviCheck.Consequences

/-!
# Signature and axiom audit

The first block prints the imported conventions and conditional statements.
The following blocks check every named public declaration in this overlay.
Private helpers are checked inside their defining modules.
-/
set_option autoImplicit false

#print CharTwo.AffineGroup.Reductive
#print CharTwo.AffineGroup.Smooth
#print CharTwo.AffineGroup.GeometricallyConnected
#print CharTwo.AffineGroup.TrivialRadical
#print CharTwo.AffineGroup.Unipotent
#print CharTwo.AffineGroup.Torus.central
#print CharTwo.AffineGroup.Hom.ClosedImmersion
#print CharTwo.AstraSprint.Levi.IsLevi
#print CharTwo.ExtensionA204.SplittingUpgrades.LeviGoodRestriction
#print CharTwo.AffineGroup.Flag.Data.GoodFiltration
#print CharTwo.ExtensionA204.OrbitAndOrdinary.GoodFiltrationSub
#print CharTwo.AffineGroup.Flag.Data.nabla
#print CharTwo.AffineGroup.Induced
#print CharTwo.AffineGroup.Flag.Data.costandard
#print CharTwo.AffineGroup.Flag.Data.RationalInduction
#check @CharTwo.AffineGroup.Flag.Data.induction_adjunction
#print axioms CharTwo.AffineGroup.Flag.Data.induction_adjunction
#print CharTwo.AffineGroup.Representation.TestMap
#print CharTwo.AffineGroup.F
#print CharTwo.Symbol.F
#print CharTwo.Untwist.extend
#check @CharTwo.Untwist.val_smul
#check @CharTwo.AffineGroup.AlgebraAction.untwist_act
#check @CharTwo.AffineGroup.Hom.pullExt_degree
#check @CharTwo.AffineGroup.Hom.pullT_mem
#check @CharTwo.AstraSprint.Levi.strict_descend
#check @Rev59.Overlay.theoremA_levi_splitting_compat_field
#check @CharTwo.AstraSprint.Levi.isLevi_of_centralizer
#print CharTwo.RootDataExistence
#check @CharTwo.root_data_existence
#check @Rev59.Overlay.theoremA_levi_surjective_field_of_good
#check @Rev59.Overlay.theoremA_levi_factorization_field_of_good
#check @Rev59.Overlay.theoremB_levi_good_kernel_of_good
#print axioms Rev59.Overlay.theoremA_levi_surjective_field_of_good
#print axioms Rev59.Overlay.theoremA_levi_factorization_field_of_good
#print axioms Rev59.Overlay.theoremB_levi_good_kernel_of_good

/-! ## Restriction -/
#check @LeviCheck.leviGoodRestriction
#print axioms LeviCheck.leviGoodRestriction
#check @LeviCheck.tateGoodRestriction
#print axioms LeviCheck.tateGoodRestriction

/-! ## Statements -/
#check @LeviCheck.theoremA_levi_surjective
#print axioms LeviCheck.theoremA_levi_surjective
#check @LeviCheck.theoremA_levi_surjective_field
#print axioms LeviCheck.theoremA_levi_surjective_field
#check @LeviCheck.theoremA_levi_factorization_field
#print axioms LeviCheck.theoremA_levi_factorization_field
#check @LeviCheck.theoremB_levi_good_kernel
#print axioms LeviCheck.theoremB_levi_good_kernel

/-! ## Consequences -/
#print LeviCheck.RationalRestriction
#check @LeviCheck.RationalRestriction
#print axioms LeviCheck.RationalRestriction
#check @LeviCheck.rational_restriction
#print axioms LeviCheck.rational_restriction
#check @LeviCheck.theoremA_levi_images_field
#print axioms LeviCheck.theoremA_levi_images_field
#check @LeviCheck.onto_untwist
#print axioms LeviCheck.onto_untwist
#check @LeviCheck.theoremB_levi_rational
#print axioms LeviCheck.theoremB_levi_rational

/-! ## Modules -/
#check @LeviCheck.restrict_points
#print axioms LeviCheck.restrict_points
#check @LeviCheck.bounded_chain
#print axioms LeviCheck.bounded_chain
#check @LeviCheck.levi_refine_module
#print axioms LeviCheck.levi_refine_module

/-! ## AllFlags -/
#check @LeviCheck.levi_induced_chain
#print axioms LeviCheck.levi_induced_chain
#check @LeviCheck.levi_refine_algebra
#print axioms LeviCheck.levi_refine_algebra

/-! ## Sections -/
#check @LeviCheck.stable_induced
#print axioms LeviCheck.stable_induced
#check @LeviCheck.weight_pow
#print axioms LeviCheck.weight_pow
#check @LeviCheck.lift_product
#print axioms LeviCheck.lift_product
#check @LeviCheck.lift_span
#print axioms LeviCheck.lift_span
#check @LeviCheck.descend_power
#print axioms LeviCheck.descend_power
#check @LeviCheck.full_induced
#print axioms LeviCheck.full_induced
#check @LeviCheck.chain_induced
#print axioms LeviCheck.chain_induced
#check @LeviCheck.levi_induced_chains
#print axioms LeviCheck.levi_induced_chains

/-! ## FiniteCriterion -/
#print LeviCheck.Full
#check @LeviCheck.Full
#print axioms LeviCheck.Full
#check @LeviCheck.top_weight
#print axioms LeviCheck.top_weight
#check @LeviCheck.Full.matrix_mem
#print axioms LeviCheck.Full.matrix_mem
#check @LeviCheck.Full.matrix_translate
#print axioms LeviCheck.Full.matrix_translate
#check @LeviCheck.Full.ker_stable
#print axioms LeviCheck.Full.ker_stable
#check @LeviCheck.Full.ker_full
#print axioms LeviCheck.Full.ker_full
#check @LeviCheck.Full.matrix_onto
#print axioms LeviCheck.Full.matrix_onto
#check @LeviCheck.Full.step
#print axioms LeviCheck.Full.step
#check @LeviCheck.Full.chain
#print axioms LeviCheck.Full.chain

/-! ## Strict -/
#check @LeviCheck.next_stage
#print axioms LeviCheck.next_stage
#print LeviCheck.StrictStages
#check @LeviCheck.StrictStages
#print axioms LeviCheck.StrictStages
#check @LeviCheck.reindex
#print axioms LeviCheck.reindex
#check @LeviCheck.finite_stage
#print axioms LeviCheck.finite_stage
#check @LeviCheck.strict_sub
#print axioms LeviCheck.strict_sub
#check @LeviCheck.strict_algebra
#print axioms LeviCheck.strict_algebra

/-! ## Refine -/
#check @LeviCheck.Refine.along_act
#print axioms LeviCheck.Refine.along_act
#print LeviCheck.Refine.Step
#check @LeviCheck.Refine.Step
#print axioms LeviCheck.Refine.Step
#check @LeviCheck.Refine.pull_chain
#print axioms LeviCheck.Refine.pull_chain
#check @LeviCheck.Refine.coordinate_range
#print axioms LeviCheck.Refine.coordinate_range
#check @LeviCheck.Refine.restrict_step
#print axioms LeviCheck.Refine.restrict_step
#check @LeviCheck.Refine.refine_filtration
#print axioms LeviCheck.Refine.refine_filtration
#check @LeviCheck.Refine.refine_rational
#print axioms LeviCheck.Refine.refine_rational
#check @LeviCheck.Refine.leviGoodRestriction
#print axioms LeviCheck.Refine.leviGoodRestriction
#check @LeviCheck.Refine.tateGoodRestriction
#print axioms LeviCheck.Refine.tateGoodRestriction

/-! ## Rational -/
#check @LeviCheck.SubStages.exists_rep
#print axioms LeviCheck.SubStages.exists_rep
#check @LeviCheck.SubStages.rep
#print axioms LeviCheck.SubStages.rep
#check @LeviCheck.SubStages.subtype
#print axioms LeviCheck.SubStages.subtype
#check @LeviCheck.SubStages.points
#print axioms LeviCheck.SubStages.points
#check @LeviCheck.SubStages.nested
#print axioms LeviCheck.SubStages.nested
#check @LeviCheck.SubStages.step
#print axioms LeviCheck.SubStages.step
#check @LeviCheck.SubStages.over
#print axioms LeviCheck.SubStages.over
#check @LeviCheck.SubStages.over_mono
#print axioms LeviCheck.SubStages.over_mono
#check @LeviCheck.SubStages.over_stable
#print axioms LeviCheck.SubStages.over_stable
#check @LeviCheck.SubStages.over_union
#print axioms LeviCheck.SubStages.over_union
#check @LeviCheck.SubStages.over_kernel
#print axioms LeviCheck.SubStages.over_kernel
#print LeviCheck.RationalSub
#check @LeviCheck.RationalSub
#print axioms LeviCheck.RationalSub
#check @LeviCheck.rational_sub
#print axioms LeviCheck.rational_sub

/-! ## Leading -/
#print LeviCheck.Leading
#check @LeviCheck.Leading
#print axioms LeviCheck.Leading
#check @LeviCheck.Leading.eq
#print axioms LeviCheck.Leading.eq
#check @LeviCheck.Leading.level
#print axioms LeviCheck.Leading.level
#check @LeviCheck.Leading.translate
#print axioms LeviCheck.Leading.translate
#check @LeviCheck.Leading.zero
#print axioms LeviCheck.Leading.zero
#check @LeviCheck.Leading.add
#print axioms LeviCheck.Leading.add
#check @LeviCheck.Leading.smul
#print axioms LeviCheck.Leading.smul
#check @LeviCheck.Leading.of_highest
#print axioms LeviCheck.Leading.of_highest
#check @LeviCheck.Leading.mul
#print axioms LeviCheck.Leading.mul
#check @LeviCheck.Leading.one
#print axioms LeviCheck.Leading.one

/-! ## Propagation -/
#check @LeviCheck.separate_square_terms
#print axioms LeviCheck.separate_square_terms
#check @LeviCheck.proj_square
#print axioms LeviCheck.proj_square
#check @LeviCheck.act_square
#print axioms LeviCheck.act_square
#check @LeviCheck.RootTrace
#print axioms LeviCheck.RootTrace
#check @LeviCheck.Generates
#print axioms LeviCheck.Generates
#print LeviCheck.CanonicalTrace
#check @LeviCheck.CanonicalTrace
#print axioms LeviCheck.CanonicalTrace
#check @LeviCheck.CanonicalTrace.propagate
#print axioms LeviCheck.CanonicalTrace.propagate

/-! ## Descent -/
#check @LeviCheck.along_points
#print axioms LeviCheck.along_points
#check @LeviCheck.along_left
#print axioms LeviCheck.along_left
#check @LeviCheck.CanonicalTrace.descend
#print axioms LeviCheck.CanonicalTrace.descend
#check @LeviCheck.rootTrace_of_affine
#print axioms LeviCheck.rootTrace_of_affine
#print LeviCheck.RootPlacement
#check @LeviCheck.RootPlacement
#print axioms LeviCheck.RootPlacement
#check @LeviCheck.trace_for_placement
#print axioms LeviCheck.trace_for_placement

/-! ## Canonical -/
#check @LeviCheck.Canonical.exists_extremal_square
#print axioms LeviCheck.Canonical.exists_extremal_square
#check @LeviCheck.Canonical.exists_canonical
#print axioms LeviCheck.Canonical.exists_canonical

/-! ## PowerGraded -/
#check @LeviCheck.Power.piece
#print axioms LeviCheck.Power.piece
#check @LeviCheck.Power.piece_prod
#print axioms LeviCheck.Power.piece_prod
#check @LeviCheck.Power.piece_unit
#print axioms LeviCheck.Power.piece_unit
#check @LeviCheck.Power.piece_gen
#print axioms LeviCheck.Power.piece_gen
#check @LeviCheck.Power.piece_mul
#print axioms LeviCheck.Power.piece_mul
#check @LeviCheck.Power.piece_pow
#print axioms LeviCheck.Power.piece_pow
#check @LeviCheck.Power.piece_stable
#print axioms LeviCheck.Power.piece_stable
#check @LeviCheck.Power.ray
#print axioms LeviCheck.Power.ray
#check @LeviCheck.Power.ray_coeff
#print axioms LeviCheck.Power.ray_coeff
#check @LeviCheck.Power.homogeneous_relation
#print axioms LeviCheck.Power.homogeneous_relation
#check @LeviCheck.Power.piece_induced
#print axioms LeviCheck.Power.piece_induced
#check @LeviCheck.Power.piece_id
#print axioms LeviCheck.Power.piece_id
#check @LeviCheck.Power.section_integral
#print axioms LeviCheck.Power.section_integral

/-! ## PowerFiber -/
#check @LeviCheck.Power.Rel
#print axioms LeviCheck.Power.Rel
#check @LeviCheck.Power.Rel.translate
#print axioms LeviCheck.Power.Rel.translate
#check @LeviCheck.Power.Rel.piece_eval
#print axioms LeviCheck.Power.Rel.piece_eval
#check @LeviCheck.Power.evalAt
#print axioms LeviCheck.Power.evalAt
#check @LeviCheck.Power.evalAt_C
#print axioms LeviCheck.Power.evalAt_C
#check @LeviCheck.Power.evalAt_X
#print axioms LeviCheck.Power.evalAt_X
#check @LeviCheck.Power.Rel.on_algebra
#print axioms LeviCheck.Power.Rel.on_algebra
#check @LeviCheck.Power.values_algebraic
#print axioms LeviCheck.Power.values_algebraic
#check @LeviCheck.Power.character_onto
#print axioms LeviCheck.Power.character_onto
#check @LeviCheck.Power.Rel.conjugate
#print axioms LeviCheck.Power.Rel.conjugate
#check @LeviCheck.Power.eig_zero_off_top
#print axioms LeviCheck.Power.eig_zero_off_top
#check @LeviCheck.Power.eig_top_minor
#print axioms LeviCheck.Power.eig_top_minor
#check @LeviCheck.Power.Rel.off_top
#print axioms LeviCheck.Power.Rel.off_top
#check @LeviCheck.Power.Rel.at_one
#print axioms LeviCheck.Power.Rel.at_one
#check @LeviCheck.Power.section_constant
#print axioms LeviCheck.Power.section_constant
#check @LeviCheck.Power.rational_power
#print axioms LeviCheck.Power.rational_power

/-! ## PowerDenominator -/
#check @LeviCheck.Power.denominators
#print axioms LeviCheck.Power.denominators
#check @LeviCheck.Power.denominators_stable
#print axioms LeviCheck.Power.denominators_stable
#check @LeviCheck.Power.clear_finset
#print axioms LeviCheck.Power.clear_finset
#check @LeviCheck.Power.clear_orbit
#print axioms LeviCheck.Power.clear_orbit
#check @LeviCheck.Power.minor_mem_of_stable
#print axioms LeviCheck.Power.minor_mem_of_stable
#check @LeviCheck.Power.minor_denominator
#print axioms LeviCheck.Power.minor_denominator

/-! ## Power -/
#check @LeviCheck.Power.clear_powers
#print axioms LeviCheck.Power.clear_powers
#check @LeviCheck.Power.clear_coefficient
#print axioms LeviCheck.Power.clear_coefficient
#check @LeviCheck.Power.clear_integral
#print axioms LeviCheck.Power.clear_integral
#check @LeviCheck.Power.section_power_of_minor
#print axioms LeviCheck.Power.section_power_of_minor
#check @LeviCheck.Power.section_power
#print axioms LeviCheck.Power.section_power

/-! ## PositionGeneration -/
#check @LeviCheck.Position.shorter
#print axioms LeviCheck.Position.shorter
#check @LeviCheck.Position.all_roots_of_simple
#print axioms LeviCheck.Position.all_roots_of_simple
#check @LeviCheck.Position.simple_generate
#print axioms LeviCheck.Position.simple_generate

/-! ## PositionChamber -/
#check @LeviCheck.Position.lex_sign
#print axioms LeviCheck.Position.lex_sign
#print LeviCheck.Position.Chamber
#check @LeviCheck.Position.Chamber
#print axioms LeviCheck.Position.Chamber
#check @LeviCheck.Position.Chamber.flag
#print axioms LeviCheck.Position.Chamber.flag
#check @LeviCheck.Position.Chamber.roots
#print axioms LeviCheck.Position.Chamber.roots
#check @LeviCheck.Position.ordered_chamber
#print axioms LeviCheck.Position.ordered_chamber

/-! ## Position -/
#check @LeviCheck.Position.tangent_weight_iff
#print axioms LeviCheck.Position.tangent_weight_iff
#check @LeviCheck.Position.central_line
#print axioms LeviCheck.Position.central_line
#check @LeviCheck.Position.position_by_line
#print axioms LeviCheck.Position.position_by_line
#check @LeviCheck.Position.simple_of_face
#print axioms LeviCheck.Position.simple_of_face
#check @LeviCheck.Position.push_parameter
#print axioms LeviCheck.Position.push_parameter
#check @LeviCheck.Position.parameter_pair
#print axioms LeviCheck.Position.parameter_pair
#check @LeviCheck.Position.scale_nonzero
#print axioms LeviCheck.Position.scale_nonzero
#check @LeviCheck.Position.exists_standard
#print axioms LeviCheck.Position.exists_standard
