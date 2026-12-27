import CharTwo.SymbolParityFiber

/-! # Axiom checks for the parity action and odd vanishing -/

#print axioms CharTwo.AffineGroup.Flag.Data.Parity
#print axioms CharTwo.AffineGroup.Flag.Data.parityPair
#print axioms CharTwo.AffineGroup.Flag.Data.paritySign
#print axioms CharTwo.AffineGroup.Flag.Data.paritySign_sq
#print axioms CharTwo.AffineGroup.Flag.Data.paritySign_ne
#print axioms CharTwo.AffineGroup.Flag.Data.paritySign_cast
#print axioms CharTwo.AffineGroup.Flag.Data.paritySign_orient
#print axioms CharTwo.AffineGroup.Flag.Data.parityPair_self
#print axioms CharTwo.AffineGroup.Flag.Data.parityPair_left
#print axioms CharTwo.AffineGroup.Flag.Data.Parity.orthogonal
#print axioms CharTwo.AffineGroup.Flag.Data.Parity.right
#print axioms CharTwo.AffineGroup.Flag.Data.Parity.mod_right

#print axioms CharTwo.AffineGroup.Flag.Data.paritySupport
#print axioms CharTwo.AffineGroup.Flag.Data.parityFixed
#print axioms CharTwo.AffineGroup.Flag.Data.parityLayer
#print axioms CharTwo.AffineGroup.Flag.Data.mem_paritySupport
#print axioms CharTwo.AffineGroup.Flag.Data.mem_parityFixed
#print axioms CharTwo.AffineGroup.Flag.Data.mem_parityLayer
#print axioms CharTwo.AffineGroup.Flag.Data.Parity.member
#print axioms CharTwo.AffineGroup.Flag.Data.Parity.support_sum
#print axioms CharTwo.AffineGroup.Flag.Data.Parity.singleton
#print axioms CharTwo.AffineGroup.Flag.Data.Parity.in_layer
#print axioms CharTwo.AffineGroup.Flag.Data.Parity.multiple

#print axioms CharTwo.AffineGroup.Flag.Data.Parity.axis
#print axioms CharTwo.AffineGroup.Flag.Data.Parity.gamma
#print axioms CharTwo.AffineGroup.Flag.Data.Parity.across
#print axioms CharTwo.AffineGroup.Flag.Data.Parity.same_support
#print axioms CharTwo.AffineGroup.Flag.Data.Parity.reflect
#print axioms CharTwo.AffineGroup.Flag.Data.Parity.reflect_ne
#print axioms CharTwo.AffineGroup.Flag.Data.Parity.reflect_twice
#print axioms CharTwo.AffineGroup.Flag.Data.Parity.reflect_cast
#print axioms CharTwo.AffineGroup.Flag.Data.Parity.reflect_sum

#print axioms CharTwo.AffineGroup.Flag.Data.paritySide
#print axioms CharTwo.AffineGroup.Flag.Data.parityCross
#print axioms CharTwo.AffineGroup.Flag.Data.Parity.binary
#print axioms CharTwo.AffineGroup.Flag.Data.Parity.side_flip
#print axioms CharTwo.AffineGroup.Flag.Data.Parity.cross_flip
#print axioms CharTwo.AffineGroup.Flag.Data.Parity.cross_stable
#print axioms CharTwo.AffineGroup.Flag.Data.Parity.select
#print axioms CharTwo.AffineGroup.Flag.Data.Parity.correction
#print axioms CharTwo.AffineGroup.Flag.Data.Parity.three

#print axioms CharTwo.AffineGroup.Flag.Data.parityProduct
#print axioms CharTwo.AffineGroup.Flag.Data.Parity.cross_comm
#print axioms CharTwo.AffineGroup.Flag.Data.Parity.cross_ne
#print axioms CharTwo.AffineGroup.Flag.Data.Parity.axis_even
#print axioms CharTwo.AffineGroup.Flag.Data.Parity.two_sum
#print axioms CharTwo.AffineGroup.Flag.Data.Parity.sum_products
#print axioms CharTwo.AffineGroup.Flag.Data.Parity.product_positive
#print axioms CharTwo.AffineGroup.Flag.Data.Parity.no_even
#print axioms CharTwo.AffineGroup.Flag.Data.Parity.split_product

#print axioms CharTwo.AffineGroup.Flag.Data.Parity.left_three
#print axioms CharTwo.AffineGroup.Flag.Data.Parity.left_other
#print axioms CharTwo.AffineGroup.Flag.Data.Parity.right_three
#print axioms CharTwo.AffineGroup.Flag.Data.Parity.right_other
#print axioms CharTwo.AffineGroup.Flag.Data.Parity.exchange
#print axioms CharTwo.AffineGroup.Flag.Data.Parity.exchange_mem

#print axioms CharTwo.AffineGroup.Flag.Data.Parity.odd_axis
#print axioms CharTwo.AffineGroup.Flag.Data.Parity.exchange_cross
#print axioms CharTwo.AffineGroup.Flag.Data.Parity.exchange_raw
#print axioms CharTwo.AffineGroup.Flag.Data.Parity.exchange_back

#print axioms CharTwo.AffineGroup.Flag.Data.paritySwap
#print axioms CharTwo.AffineGroup.Flag.Data.Parity.swap_pair
#print axioms CharTwo.AffineGroup.Flag.Data.Parity.cross_zero
#print axioms CharTwo.AffineGroup.Flag.Data.Parity.layer_sum

#print axioms CharTwo.AffineGroup.Flag.Data.Parity.height_root
#print axioms CharTwo.AffineGroup.Flag.Data.Parity.off_fixed
#print axioms CharTwo.AffineGroup.Flag.Data.Parity.off_cascade
#print axioms CharTwo.AffineGroup.Flag.Data.Parity.congruent_cast
#print axioms CharTwo.AffineGroup.Flag.Data.Parity.congruent

#print axioms CharTwo.AffineGroup.Flag.Data.parity
#print axioms CharTwo.AffineGroup.Flag.Data.degree_mod_height
#print axioms CharTwo.AffineGroup.Flag.Data.height_root_even

#print axioms CharTwo.AffineGroup.Flag.Data.zeta_power
#print axioms CharTwo.AffineGroup.Flag.Data.zetaChart
#print axioms CharTwo.AffineGroup.Flag.Data.zetaTorus
#print axioms CharTwo.AffineGroup.Flag.Data.zeta
#print axioms CharTwo.AffineGroup.Flag.Data.zetaTorus_chart
#print axioms CharTwo.AffineGroup.Flag.Data.zeta_natural
#print axioms CharTwo.AffineGroup.Flag.Data.zetaTorus_eval
#print axioms CharTwo.AffineGroup.Flag.Data.zeta_even

#print axioms CharTwo.AffineGroup.Flag.Data.parity_parameter
#print axioms CharTwo.AffineGroup.Flag.Data.zeta_parameter
#print axioms CharTwo.AffineGroup.Flag.Data.zeta_torus

#print axioms CharTwo.AffineGroup.commute_of_dense

#print axioms CharTwo.AffineGroup.Flag.Data.zeta_commute
#print axioms CharTwo.AffineGroup.Flag.Data.zeta_central
#print axioms CharTwo.AffineGroup.Flag.Data.zeta_scheme_center

#print axioms CharTwo.AffineGroup.Flag.Data.zeta_weight
#print axioms CharTwo.AffineGroup.Flag.Data.zeta_section
#print axioms CharTwo.AffineGroup.Flag.Data.zeta_induced_weight

#print axioms CharTwo.AffineGroup.Flag.Data.zeta_split
#print axioms CharTwo.AffineGroup.Flag.Data.test_scalar
#print axioms CharTwo.AffineGroup.Flag.Data.zeta_induced_tmul
#print axioms CharTwo.AffineGroup.Flag.Data.zeta_induced

#print axioms CharTwo.AffineGroup.Flag.Data.Parity.sign
#print axioms CharTwo.AffineGroup.Flag.Data.Parity.sign_ne
#print axioms CharTwo.AffineGroup.Flag.Data.Parity.sign_detects
#print axioms CharTwo.AffineGroup.Flag.Data.induced_weight_parity

#print axioms CharTwo.AffineGroup.Flag.Data.weight_mod_degree
#print axioms CharTwo.AffineGroup.Flag.Data.cup_weight_parity
#print axioms CharTwo.AffineGroup.Flag.Data.ext_weight_parity

#print axioms CharTwo.AffineGroup.Flag.Data.cup_parity_stable
#print axioms CharTwo.AffineGroup.Flag.Data.ext_parity_stable
#print axioms CharTwo.AffineGroup.Flag.Data.zeta_cup_tmul
#print axioms CharTwo.AffineGroup.Flag.Data.zeta_ext_tmul
#print axioms CharTwo.AffineGroup.Flag.Data.zeta_cup
#print axioms CharTwo.AffineGroup.Flag.Data.zeta_ext

#print axioms CharTwo.AffineGroup.Flag.Data.ParityPiece
#print axioms CharTwo.AffineGroup.Flag.Data.parity_piece
#print axioms CharTwo.AffineGroup.Flag.Data.cup_parity_piece
#print axioms CharTwo.AffineGroup.Flag.Data.ext_parity_piece

#print axioms CharTwo.AffineGroup.Flag.Data.parity_root_sum
#print axioms CharTwo.AffineGroup.Flag.Data.parity_shift
#print axioms CharTwo.AffineGroup.Flag.Data.gamma_differences
#print axioms CharTwo.AffineGroup.Flag.Data.degree_even_iff

#print axioms CharTwo.AffineGroup.Flag.Data.cup_degree_support
#print axioms CharTwo.AffineGroup.Flag.Data.parity_zero_iff
#print axioms CharTwo.AffineGroup.Flag.Data.ext_degree_support
#print axioms CharTwo.AffineGroup.Flag.Data.cup_odd_iff
#print axioms CharTwo.AffineGroup.Flag.Data.ext_odd_iff

#print axioms CharTwo.AffineGroup.Flag.Data.mu_two_reduced
#print axioms CharTwo.AffineGroup.Flag.Data.zeta_reduced
#print axioms CharTwo.AffineGroup.Flag.Data.zeta_trivial
#print axioms CharTwo.AffineGroup.Flag.Data.zeta_sign_iff
#print axioms CharTwo.AffineGroup.Flag.Data.zeta_trivial_iff

#print axioms CharTwo.AffineGroup.SchemeCenterless
#print axioms CharTwo.AffineGroup.Flag.Data.adjoint_heights
#print axioms CharTwo.AffineGroup.adjoint_odd
#print axioms CharTwo.AffineGroup.Flag.Data.root_span_even
#print axioms CharTwo.AffineGroup.Flag.Data.root_lattice_odd

#print axioms CharTwo.AffineGroup.Isomorphism.Alignment.zeta
#print axioms CharTwo.AffineGroup.Isomorphism.zeta
#print axioms CharTwo.AffineGroup.Flag.Data.zeta_independent

#print axioms CharTwo.PGL2.sl_zeta
#print axioms CharTwo.PGL2.sl_zeta_sign_ne
#print axioms CharTwo.PGL2.pgl_zeta

#print axioms CharTwo.AffineGroup.Flag.Data.mu_two_mod
#print axioms CharTwo.AffineGroup.Flag.Data.parity_piece_mod
#print axioms CharTwo.AffineGroup.Flag.Data.ParityAt
#print axioms CharTwo.AffineGroup.Flag.Data.parity_at
#print axioms CharTwo.CorollaryParity
#print axioms CharTwo.corollaryParity

#print axioms CharTwo.MuTwo.functor
#print axioms CharTwo.MuTwo.ideal
#print axioms CharTwo.MuTwo.t
#print axioms CharTwo.MuTwo.sq
#print axioms CharTwo.MuTwo.finite_type
#print axioms CharTwo.MuTwo.evaluate
#print axioms CharTwo.MuTwo.eval_t
#print axioms CharTwo.MuTwo.hom_ext
#print axioms CharTwo.MuTwo.chart
#print axioms CharTwo.MuTwo.coordinates
#print axioms CharTwo.MuTwo.points
#print axioms CharTwo.MuTwo.points_t
#print axioms CharTwo.MuTwo.natural
#print axioms CharTwo.AffineGroup.Flag.Data.zeta_represented
#print axioms CharTwo.AffineGroup.Flag.Data.zetaHom
#print axioms CharTwo.AffineGroup.Flag.Data.zetaHom_point

#print axioms CharTwo.MuTwo.t_groupLike
#print axioms CharTwo.MuTwo.t_ne_one
#print axioms CharTwo.MuTwo.t_pow_eq
#print axioms CharTwo.AffineGroup.Flag.Data.zeta_coact
#print axioms CharTwo.AffineGroup.Flag.Data.zeta_cup_coact
#print axioms CharTwo.AffineGroup.Flag.Data.zeta_ext_coact
#print axioms CharTwo.AffineGroup.Flag.Data.zetaHom_independent
#print axioms CharTwo.AffineGroup.Flag.Data.zetaHom_central

#print axioms CharTwo.AffineGroup.Flag.Data.zetaHom_pull_odd
#print axioms CharTwo.AffineGroup.Flag.Data.zetaHom_immersion
#print axioms CharTwo.AffineGroup.Flag.Data.zetaHom_immersion_iff
#print axioms CharTwo.AffineGroup.Flag.Data.zetaHom_alternative

#print axioms CharTwo.PGL2.sl_zeta_closed
#print axioms CharTwo.PGL2.sl_zeta_range
#print axioms CharTwo.PGL2.projection_zeta
