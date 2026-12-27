import CharTwo.ExampleSL3

/-!
# Axiom audit for the `SL₃` formalization (`ex:sl3` and `rem:slthree`)

Every main definition and theorem in the `CharTwo.SL3` suite depends only on
the three standard axioms `[propext, Classical.choice, Quot.sound]`.
-/

-- 1. Group `SL₃` and reductivity
#print axioms CharTwo.SL3.coordinates
#print axioms CharTwo.SL3.points
#print axioms CharTwo.SL3.finite_type
#print axioms CharTwo.SL3.smooth
#print axioms CharTwo.SL3.connected
#print axioms CharTwo.SL3.trivial_radical
#print axioms CharTwo.SL3.noncommutative
#print axioms CharTwo.SL3.functor_reductive
#print axioms CharTwo.SL3.reductive
#print axioms CharTwo.SL3.domain
#print axioms CharTwo.SL3.theoremA

-- 2. Tangent space, cotangent ring, Lie algebra `sl₃`, differential, restricted square
#print axioms CharTwo.SL3.trace_jet
#print axioms CharTwo.SL3.tangent
#print axioms CharTwo.SL3.cotangent
#print axioms CharTwo.SL3.d_Z
#print axioms CharTwo.SL3.equations
#print axioms CharTwo.SL3.lieEquiv
#print axioms CharTwo.SL3.lie_dimension
#print axioms CharTwo.SL3.lie_rsq
#print axioms CharTwo.SL3.lie_conj
#print axioms CharTwo.SL3.lie_conj_inv
#print axioms CharTwo.SL3.adj_entry

-- 3. Standard torus, Borel, opposite Borel, root datum `A₂`, cascade, `f = 0`
#print axioms CharTwo.SL3.stdTorus
#print axioms CharTwo.SL3.stdTorus_maximal
#print axioms CharTwo.SL3.upper_borel
#print axioms CharTwo.SL3.lower_borel
#print axioms CharTwo.SL3.stdFlag
#print axioms CharTwo.SL3.stdData
#print axioms CharTwo.SL3.stdData_N
#print axioms CharTwo.SL3.stdData_r
#print axioms CharTwo.SL3.stdData_D
#print axioms CharTwo.SL3.stdData_range_sub
#print axioms CharTwo.SL3.stdData_f
#print axioms CharTwo.SL3.stdData_t₀
#print axioms CharTwo.SL3.stdData_mem_Γ
#print axioms CharTwo.SL3.stdData_mem_Λ
#print axioms CharTwo.SL3.stdIndex
#print axioms CharTwo.SL3.stdData_degree_multiple
#print axioms CharTwo.SL3.stdData_height_multiple
#print axioms CharTwo.SL3.odd_cohomology_vanishes

-- 4. Remark `rem:slthree`
#print axioms CharTwo.SL3.X_lie
#print axioms CharTwo.SL3.X_rsq
#print axioms CharTwo.SL3.X_neg_cascade
#print axioms CharTwo.SL3.φ
#print axioms CharTwo.SL3.φ_eval
#print axioms CharTwo.SL3.φ_eq_orbitAt
#print axioms CharTwo.SL3.φ_rightFixed_scheme
#print axioms CharTwo.SL3.φ_mem_R_X
#print axioms CharTwo.SL3.φ_eval_s2
#print axioms CharTwo.SL3.φ_ne_zero
#print axioms CharTwo.SL3.φ_left_weight
#print axioms CharTwo.SL3.α₁_not_mem_Γ
#print axioms CharTwo.SL3.remark_slthree

-- 5. Quadric `R₆`, diagonal subalgebra `Diag`, normality
#print axioms CharTwo.SL3.qPoly_irreducible
#print axioms CharTwo.SL3.R6_domain
#print axioms CharTwo.SL3.Diag_domain
#print axioms CharTwo.SL3.mem_Diag_iff_projDiff
#print axioms CharTwo.SL3.RPiece_le_Diag
#print axioms CharTwo.SL3.Diag_cancel
#print axioms CharTwo.SL3.ufd_integrallyClosed
#print axioms CharTwo.SL3.rx0_prime
#print axioms CharTwo.SL3.R6_normal
#print axioms CharTwo.SL3.Diag_normal

-- 6. Restricted nullcone characterization and graded isomorphism `Cone ≃ₐ[K] Diag`
#print axioms CharTwo.SL3.sl3_sq_zero_tfae
#print axioms CharTwo.SL3.coneEntry_trace
#print axioms CharTwo.SL3.coneEntry_sq
#print axioms CharTwo.SL3.coneEntry_minor
#print axioms CharTwo.SL3.ker_segreHom
#print axioms CharTwo.SL3.coneIso
#print axioms CharTwo.SL3.coneIso_entry
#print axioms CharTwo.SL3.coneIso_graded
#print axioms CharTwo.SL3.cone_domain
#print axioms CharTwo.SL3.cone_normal

-- 7. Hilbert series and exact dimension formula `(a + 1)³`
#print axioms CharTwo.SL3.choose_sq_sub_eq_cube
#print axioms CharTwo.SL3.finrank_P6Piece
#print axioms CharTwo.SL3.finrank_RPiece_choose
#print axioms CharTwo.SL3.finrank_RPiece
#print axioms CharTwo.SL3.finrank_DiagPiece
#print axioms CharTwo.SL3.finrank_coneDegree

-- 8. Example `ex:sl3`: `H_{SL₃} = k[N_{SL₃}]²`, multiplication via `Diag`, Theorem B
#print axioms CharTwo.SL3.sq_mem_coneDegree_iff
#print axioms CharTwo.SL3.firstInvariants_eq_squares
#print axioms CharTwo.SL3.evalH_range_eq_squares
#print axioms CharTwo.SL3.evalH_range_as_set
#print axioms CharTwo.SL3.coneEntry_sq_mem_coneDegree
#print axioms CharTwo.SL3.squares_cone_eq_adjoin_entries
#print axioms CharTwo.SL3.coneToUntwistSquares
#print axioms CharTwo.SL3.extUntwistCone
#print axioms CharTwo.SL3.extUntwistCone_sq
#print axioms CharTwo.SL3.extUntwistCone_graded
#print axioms CharTwo.SL3.extUntwistDiag
#print axioms CharTwo.SL3.cupUntwistDiag
#print axioms CharTwo.SL3.extUntwistDiag_graded
#print axioms CharTwo.SL3.cupUntwistDiag_graded
#print axioms CharTwo.SL3.finrank_firstExtq_even
#print axioms CharTwo.SL3.finrank_Hq_even
#print axioms CharTwo.SL3.finrank_nabla
#print axioms CharTwo.SL3.odd_cohomology_vanish

-- 9. Top-level theorems
#print axioms CharTwo.SL3.exampleSL3_anyField
#print axioms CharTwo.SL3.exampleSL3
