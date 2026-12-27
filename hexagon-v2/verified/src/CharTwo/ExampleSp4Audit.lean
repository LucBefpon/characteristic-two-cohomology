import CharTwo.ExampleSp4

/-!
# Axiom audit for the `Sp₄` formalization (Proposition 10.9 / `prop:spfour` and bigrading remark)

Every main definition and theorem in the `CharTwo.Sp4` suite depends only on
the three standard axioms `[propext, Classical.choice, Quot.sound]`.
-/

-- 1. Affine group scheme `Sp₄`, smoothness, connectedness, radical, reductivity, Theorem A
#print axioms CharTwo.Sp4.coordinates
#print axioms CharTwo.Sp4.points
#print axioms CharTwo.Sp4.finite_type
#print axioms CharTwo.Sp4.smooth
#print axioms CharTwo.Sp4.connected
#print axioms CharTwo.Sp4.trivial_radical
#print axioms CharTwo.Sp4.noncommutative
#print axioms CharTwo.Sp4.functor_reductive
#print axioms CharTwo.Sp4.reductive
#print axioms CharTwo.Sp4.domain
#print axioms CharTwo.Sp4.theoremA

-- 2. Tangent space, cotangent ring `P₁₀`, Lie algebra `sp₄ ≃ Sym₄`, differential, cocycles
#print axioms CharTwo.Sp4.Z_symm
#print axioms CharTwo.Sp4.tangent
#print axioms CharTwo.Sp4.cotangent
#print axioms CharTwo.Sp4.d_Z
#print axioms CharTwo.Sp4.d_Z_diag
#print axioms CharTwo.Sp4.lieEquiv
#print axioms CharTwo.Sp4.lieSymEquiv
#print axioms CharTwo.Sp4.lie_dimension
#print axioms CharTwo.Sp4.lie_rsq
#print axioms CharTwo.Sp4.lieSym_rsq
#print axioms CharTwo.Sp4.lie_conj
#print axioms CharTwo.Sp4.lieSym_conj_inv
#print axioms CharTwo.Sp4.adj_entry
#print axioms CharTwo.Sp4.d_vPoly
#print axioms CharTwo.Sp4.d_pPoly
#print axioms CharTwo.Sp4.pCls_01_eq_23
#print axioms CharTwo.Sp4.cubic_rel_012
#print axioms CharTwo.Sp4.cubic_rel_013
#print axioms CharTwo.Sp4.cubic_rel_023
#print axioms CharTwo.Sp4.cubic_rel_123
#print axioms CharTwo.Sp4.quartic_rel

-- 3. Presentation algebra `B' K`, pentagon equivalence, diamond-lemma free basis, extension lemma
#print axioms CharTwo.Sp4.presPolyH
#print axioms CharTwo.Sp4.presH
#print axioms CharTwo.Sp4.presExt
#print axioms CharTwo.Sp4.pentEquiv
#print axioms CharTwo.Sp4.pentNFEquiv
#print axioms CharTwo.Sp4.nfEquiv
#print axioms CharTwo.Sp4.f01_mul_cancel
#print axioms CharTwo.Sp4.f42_mul_cancel
#print axioms CharTwo.Sp4.B'_coprime_dvd
#print axioms CharTwo.Sp4.extension_lemma_localization
#print axioms CharTwo.Sp4.basisEquiv
#print axioms CharTwo.Sp4.bidegPieceEquiv
#print axioms CharTwo.Sp4.finrank_bidegPiece_10
#print axioms CharTwo.Sp4.finrank_bidegPiece_01
#print axioms CharTwo.Sp4.finrank_bidegPiece_20
#print axioms CharTwo.Sp4.finrank_degPiece_2
#print axioms CharTwo.Sp4.bidegPiece_20_eq_span_vv
#print axioms CharTwo.Sp4.bidegPiece_01_eq_span_p
#print axioms CharTwo.Sp4.baseChangeB'_injective

-- 4. Torus, Borel flags, root datum `C₂`, cascade, and `OrbitAt`
#print axioms CharTwo.Sp4.stdTorus
#print axioms CharTwo.Sp4.stdTorus_maximal
#print axioms CharTwo.Sp4.upper_borel
#print axioms CharTwo.Sp4.lower_borel
#print axioms CharTwo.Sp4.stdFlag
#print axioms CharTwo.Sp4.oppFlag
#print axioms CharTwo.Sp4.stdData
#print axioms CharTwo.Sp4.oppData
#print axioms CharTwo.Sp4.stdData_N
#print axioms CharTwo.Sp4.stdData_r
#print axioms CharTwo.Sp4.stdData_D
#print axioms CharTwo.Sp4.stdData_η
#print axioms CharTwo.Sp4.stdData_twiceRho
#print axioms CharTwo.Sp4.oppData_degree_comb
#print axioms CharTwo.Sp4.oppData_height_comb
#print axioms CharTwo.Sp4.X_lie
#print axioms CharTwo.Sp4.X_rsq
#print axioms CharTwo.Sp4.X_neg_cascade
#print axioms CharTwo.Sp4.X_orbitAt

-- 5. Orbit of `(v_*, p_*)`, smooth stabilizer `J_X`, local sections, and `B' ≃ R_X`
#print axioms CharTwo.Sp4.orbMap
#print axioms CharTwo.Sp4.fixesPair_iff_stabMat
#print axioms CharTwo.Sp4.mem_stabilizer_X_iff
#print axioms CharTwo.Sp4.mem_oppFlag_Uminus_iff
#print axioms CharTwo.Sp4.stabilizer_X_eq_oppFlag_Uminus
#print axioms CharTwo.Sp4.orbitAt_Z
#print axioms CharTwo.Sp4.pullOrbit_vH
#print axioms CharTwo.Sp4.pullOrbit_pH
#print axioms CharTwo.Sp4.pullOrbit_presUntwistH
#print axioms CharTwo.Sp4.orbMap_injective
#print axioms CharTwo.Sp4.orbMapR_surjective
#print axioms CharTwo.Sp4.orbEquivR

-- 6. Graded presentation isomorphisms over every char-2 field `K`
#print axioms CharTwo.Sp4.presentationUntwistH
#print axioms CharTwo.Sp4.orbitRoot_presentationUntwistH
#print axioms CharTwo.Sp4.presPolyH_bijective
#print axioms CharTwo.Sp4.presH_bijective
#print axioms CharTwo.Sp4.presExt_bijective
#print axioms CharTwo.Sp4.presentationPolyH
#print axioms CharTwo.Sp4.presentationH
#print axioms CharTwo.Sp4.presentationExt
#print axioms CharTwo.Sp4.presentationPolyH_mem_piece
#print axioms CharTwo.Sp4.presentationH_mem_Hq
#print axioms CharTwo.Sp4.presentationExt_mem_FirstExtq
#print axioms CharTwo.Sp4.degPieceEquivHq
#print axioms CharTwo.Sp4.degPieceEquivFirstExtq
#print axioms CharTwo.Sp4.finrank_Hq_1
#print axioms CharTwo.Sp4.finrank_FirstExtq_1
#print axioms CharTwo.Sp4.finrank_Hq_2
#print axioms CharTwo.Sp4.finrank_FirstExtq_2

-- 7. Post-proof bigrading remark (`degrees.tex`, lines 575–587)
#print axioms CharTwo.Sp4.mem_oppFlag_minus_iff
#print axioms CharTwo.Sp4.orbV_eval_right_oppTorus
#print axioms CharTwo.Sp4.orbP_eval_right_oppTorus
#print axioms CharTwo.Sp4.orbV_eval_right_oppTorus_pos
#print axioms CharTwo.Sp4.orbP_eval_right_oppTorus_pos
#print axioms CharTwo.Sp4.orbMap_bideg_right_oppTorus
#print axioms CharTwo.Sp4.regular_orbMap_mem_nabla_iff
#print axioms CharTwo.Sp4.bidegEquivNabla
#print axioms CharTwo.Sp4.untwistBidegEquivNabla
#print axioms CharTwo.Sp4.untwistBidegEquivNabla_apply
#print axioms CharTwo.Sp4.untwistBidegPiece_stable_and_equivariant
#print axioms CharTwo.Sp4.oppData_height_2ω1
#print axioms CharTwo.Sp4.oppData_height_ω2
#print axioms CharTwo.Sp4.finrank_nabla_2ω1
#print axioms CharTwo.Sp4.finrank_nabla_ω2
#print axioms CharTwo.Sp4.untwistBidegPiece_20_eq_span_vv
#print axioms CharTwo.Sp4.untwistBidegPiece_01_eq_span_p
#print axioms CharTwo.Sp4.untwist_Hq_2_eq_sup
#print axioms CharTwo.Sp4.untwistBidegPiece_20_disjoint_01

-- 8. Top-level umbrella theorems
#print axioms CharTwo.Sp4.propositionSp4_anyField
#print axioms CharTwo.Sp4.propositionSp4
