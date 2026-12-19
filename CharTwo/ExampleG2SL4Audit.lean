import CharTwo.ExampleG2SL4

/-!
# Axiom audit for Example 10.6 (`CharTwo.G2SL4`)

Verifies that every main declaration across all `ExampleG2SL4*.lean` modules depends solely on
the three standard Lean axioms `[propext, Classical.choice, Quot.sound]`.
-/

-- Part 1: Concrete connected reductive group SL₄, Lie algebra, flag, A₃ root datum & invariants
#print axioms CharTwo.G2SL4.SL4.group
#print axioms CharTwo.G2SL4.SL4.reductive
#print axioms CharTwo.G2SL4.SL4.lieEquiv
#print axioms CharTwo.G2SL4.SL4.lie_dimension
#print axioms CharTwo.G2SL4.SL4.stdFlag
#print axioms CharTwo.G2SL4.SL4.stdData
#print axioms CharTwo.G2SL4.SL4.stdData_hasType
#print axioms CharTwo.G2SL4.SL4.stdData_simplyConnected
#print axioms CharTwo.G2SL4.SL4.stdData_invariants
#print axioms CharTwo.G2SL4.simplyConnected_iff_isAdjoint_G2
#print axioms CharTwo.G2SL4.typeG2_invariants
#print axioms CharTwo.G2SL4.typeA3_sc_invariants

-- Part 2a: Restricted Lie algebras psl₄, g₂, zero center, automatic restrictedness & cascade ranks
#print axioms CharTwo.G2SL4.RestrictedLie.auto_restricted_of_center_zero
#print axioms CharTwo.G2SL4.RestrictedLie.unique_squareZero_lift
#print axioms CharTwo.G2SL4.SL4.lieRestrictedEquiv
#print axioms CharTwo.G2SL4.psl4_center_zero
#print axioms CharTwo.G2SL4.psl4_unique_squareZero_lift
#print axioms CharTwo.G2SL4.finrank_psl4
#print axioms CharTwo.G2SL4.g2RLie
#print axioms CharTwo.G2SL4.g2LieIso
#print axioms CharTwo.G2SL4.g2Lie_center_zero
#print axioms CharTwo.G2SL4.finrank_range_ad_cascadeX_sl4
#print axioms CharTwo.G2SL4.finrank_range_ad_cascadeX_psl4

-- Part 2b: Central toral cohomology invariance & graded isomorphisms H(g₂) ≃ H(psl₄) ≃ H_{SL₄}
#print axioms CharTwo.G2SL4.centralToralCohomEquiv
#print axioms CharTwo.G2SL4.centralToralCohomEquiv_mem_iff
#print axioms CharTwo.G2SL4.centralToral_cone_span
#print axioms CharTwo.G2SL4.cohomPsl4ToSl4
#print axioms CharTwo.G2SL4.cohomG2ToSl4
#print axioms CharTwo.G2SL4.cohomPsl4ToSl4Ext
#print axioms CharTwo.G2SL4.cohomG2ToSl4Ext
#print axioms CharTwo.G2SL4.cohomPsl4ToSl4_degree
#print axioms CharTwo.G2SL4.cohomG2ToSl4_degree
#print axioms CharTwo.G2SL4.evalH_cohomPsl4ToSl4
#print axioms CharTwo.G2SL4.evalH_cohomG2ToSl4

-- Part 3a: Group-level field degrees (4 vs 2) and comparison for any type-G₂ group with Lie ≃ psl₄
#print axioms CharTwo.G2SL4.SL4.sqMapH_field_degree
#print axioms CharTwo.G2SL4.SL4.sqMapExt_field_degree
#print axioms CharTwo.G2SL4.typeG2_sqMapH_field_degree
#print axioms CharTwo.G2SL4.typeG2_sqMapH_field_degree_of_isAdjoint
#print axioms CharTwo.G2SL4.typeG2_sqMapExt_field_degree
#print axioms CharTwo.G2SL4.LieIsoPsl4.restrictedEquiv
#print axioms CharTwo.G2SL4.LieIsoPsl4.unique_squareZero_lift
#print axioms CharTwo.G2SL4.LieIsoPsl4.cohomH
#print axioms CharTwo.G2SL4.LieIsoPsl4.cohomExt
#print axioms CharTwo.G2SL4.LieIsoPsl4.cohomH_degree
#print axioms CharTwo.G2SL4.LieIsoPsl4.cohomExt_degree
#print axioms CharTwo.G2SL4.LieIsoPsl4.evalH_cohomH
#print axioms CharTwo.G2SL4.LieIsoPsl4.extEvaluation_cohomExt
#print axioms CharTwo.G2SL4.LieIsoPsl4.pullCone_injective
#print axioms CharTwo.G2SL4.LieIsoPsl4.pullCone_field_degree
#print axioms CharTwo.G2SL4.LieIsoPsl4.pullCone_field_degree_of_isAdjoint

-- Part 3b: Finite free degree-2 projection of cones (group-level and unconditional concrete)
#print axioms CharTwo.G2SL4.LieIsoPsl4.cone_u_sq
#print axioms CharTwo.G2SL4.LieIsoPsl4.coneEval_cCone
#print axioms CharTwo.G2SL4.LieIsoPsl4.cone_linearIndependent
#print axioms CharTwo.G2SL4.LieIsoPsl4.coneFreeBasis
#print axioms CharTwo.G2SL4.LieIsoPsl4.pullCone_finite
#print axioms CharTwo.G2SL4.pullConePsl4ToSl4_injective
#print axioms CharTwo.G2SL4.pullConeG2ToSl4_injective
#print axioms CharTwo.G2SL4.psl4Cone_linearIndependent
#print axioms CharTwo.G2SL4.g2Cone_linearIndependent
#print axioms CharTwo.G2SL4.psl4ConeFreeBasis
#print axioms CharTwo.G2SL4.g2ConeFreeBasis
#print axioms CharTwo.G2SL4.pullConePsl4ToSl4_field_degree
#print axioms CharTwo.G2SL4.pullConeG2ToSl4_field_degree
#print axioms CharTwo.G2SL4.psl4_sqMap_field_degree
#print axioms CharTwo.G2SL4.g2_sqMap_field_degree

-- Umbrella theorems
#print axioms CharTwo.G2SL4.exampleChangeType_anyField
#print axioms CharTwo.G2SL4.exampleChangeType
