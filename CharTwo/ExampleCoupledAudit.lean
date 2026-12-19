import CharTwo.ExampleCoupled

/-! # Axiom audit for the coupled central quotient `G = (SL₂ × SL₂) / μ₂^diag` -/

-- Top-level summaries
#print axioms CharTwo.Coupled.exampleCoupled
#print axioms CharTwo.Coupled.central_cover
#print axioms CharTwo.Coupled.exampleA
#print axioms CharTwo.Coupled.exampleA_natural
#print axioms CharTwo.Coupled.exampleB

-- Product groups and Künneth isomorphism
#print axioms CharTwo.Coupled.prodGroup
#print axioms CharTwo.Coupled.prodPoints
#print axioms CharTwo.Coupled.prodLie
#print axioms CharTwo.Coupled.prodLie_finrank
#print axioms CharTwo.Coupled.kunneth
#print axioms CharTwo.Coupled.kunneth_natural
#print axioms CharTwo.Coupled.pointsS2
#print axioms CharTwo.Coupled.reductiveS2
#print axioms CharTwo.Coupled.theoremA_S2

-- Coupled quotient construction, invariants, faithful flatness, and fibers
#print axioms CharTwo.Coupled.Coord
#print axioms CharTwo.Coupled.incl_injective
#print axioms CharTwo.Coupled.adjIncl_injective
#print axioms CharTwo.Coupled.diag_central_invariant_iff
#print axioms CharTwo.Coupled.rootsOfUnity_invariant_iff
#print axioms CharTwo.Coupled.dual_frame
#print axioms CharTwo.Coupled.finite
#print axioms CharTwo.Coupled.projective
#print axioms CharTwo.Coupled.presented
#print axioms CharTwo.Coupled.faithfully_flat
#print axioms CharTwo.Coupled.group
#print axioms CharTwo.Coupled.projection
#print axioms CharTwo.Coupled.toAdj
#print axioms CharTwo.Coupled.toAdj_comp_projection
#print axioms CharTwo.Coupled.same_fiber
#print axioms CharTwo.Coupled.kernel
#print axioms CharTwo.Coupled.kernel_rootsOfUnity
#print axioms CharTwo.Coupled.point_injective
#print axioms CharTwo.Coupled.local_lift
#print axioms CharTwo.Coupled.point_bijective
#print axioms CharTwo.Coupled.adjProj_point_bijective
#print axioms CharTwo.Coupled.toAdj_point_bijective
#print axioms CharTwo.Coupled.reductive
#print axioms CharTwo.Coupled.reductiveAdj
#print axioms CharTwo.Coupled.theoremA
#print axioms CharTwo.Coupled.theoremA_Adj
#print axioms CharTwo.Coupled.theoremB

-- Polynomial subalgebras and cohomology rings
#print axioms CharTwo.Coupled.mem_Even4_iff
#print axioms CharTwo.Coupled.mem_Adj4_iff
#print axioms CharTwo.Coupled.Adj4_lt_Even4
#print axioms CharTwo.Coupled.Even4_lt_top
#print axioms CharTwo.Coupled.finrank_Even4Deg2
#print axioms CharTwo.Coupled.finrank_Adj4Deg2
#print axioms CharTwo.Coupled.tateS2
#print axioms CharTwo.Coupled.tateS2_order
#print axioms CharTwo.Coupled.gradedS2
#print axioms CharTwo.Coupled.cohomologyS2
#print axioms CharTwo.Coupled.cupS2
#print axioms CharTwo.Coupled.fstHom_pullExt
#print axioms CharTwo.Coupled.sndHom_pullExt
#print axioms CharTwo.Coupled.tateAdj
#print axioms CharTwo.Coupled.orderAdj
#print axioms CharTwo.Coupled.gradedAdj
#print axioms CharTwo.Coupled.cohomologyAdj
#print axioms CharTwo.Coupled.cupAdj
#print axioms CharTwo.Coupled.finrank_Adj_FirstExtq_two
#print axioms CharTwo.Coupled.finrank_Adj_Hq_two
#print axioms CharTwo.Coupled.tate
#print axioms CharTwo.Coupled.order
#print axioms CharTwo.Coupled.pullT_strict
#print axioms CharTwo.Coupled.graded
#print axioms CharTwo.Coupled.cohomology
#print axioms CharTwo.Coupled.cup
#print axioms CharTwo.Coupled.no_odd
#print axioms CharTwo.Coupled.cup_no_odd
#print axioms CharTwo.Coupled.finrank_FirstExtq_two
#print axioms CharTwo.Coupled.finrank_Hq_two
#print axioms CharTwo.Coupled.pullExt
#print axioms CharTwo.Coupled.pullExt_range
#print axioms CharTwo.Coupled.pullH
#print axioms CharTwo.Coupled.pullH_range
#print axioms CharTwo.Coupled.toAdj_pullExt
#print axioms CharTwo.Coupled.toAdj_pullH
#print axioms CharTwo.Coupled.toAdj_pullExt_range_lt
#print axioms CharTwo.Coupled.toAdj_pullH_range_lt
#print axioms CharTwo.Coupled.mixedExt_ne_zero
#print axioms CharTwo.Coupled.mixedExt_deg_two
#print axioms CharTwo.Coupled.mixedExt_not_mem_toAdj_range
#print axioms CharTwo.Coupled.mixedH_ne_zero
#print axioms CharTwo.Coupled.mixedH_deg_two
#print axioms CharTwo.Coupled.mixedH_not_mem_toAdj_range

-- Flags, weight monoid, generators, relation, and mixed degree-2 weight
#print axioms CharTwo.Coupled.flagS2
#print axioms CharTwo.Coupled.dataS2
#print axioms CharTwo.Coupled.u1_u2_weight_S2
#print axioms CharTwo.Coupled.flagG
#print axioms CharTwo.Coupled.dataG
#print axioms CharTwo.Coupled.flagAdj
#print axioms CharTwo.Coupled.EvenPairs_generators
#print axioms CharTwo.Coupled.EvenPairs_relation
#print axioms CharTwo.Coupled.AdjPairs_lt_EvenPairs
#print axioms CharTwo.Coupled.pair11_not_mem_closure_adj
#print axioms CharTwo.Coupled.monoidEquiv
#print axioms CharTwo.Coupled.monoidEquiv_degree
#print axioms CharTwo.Coupled.monoidEquiv_height
#print axioms CharTwo.Coupled.Λ_generators
#print axioms CharTwo.Coupled.Λ_relation
#print axioms CharTwo.Coupled.mixedExt_weight
#print axioms CharTwo.Coupled.mixedH_weight
#print axioms CharTwo.Coupled.adjWeightMap_image_eq_AdjPairs
#print axioms CharTwo.Coupled.ω11_not_mem_adjWeightMap_range
#print axioms CharTwo.Coupled.all_flags_monoid
