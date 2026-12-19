import CharTwo.SymbolOrbitRanksChoice
import CharTwo.SymbolOrbitRanksRestriction

/-! # Axiom checks for the orbit lattice, presentation independence and central forms -/

#print axioms CharTwo.AffineGroup.Flag.Data.orbitOppZ
#print axioms CharTwo.AffineGroup.Flag.Data.orbitRootZ
#print axioms CharTwo.AffineGroup.Flag.Data.orbitCorootZ
#print axioms CharTwo.AffineGroup.Flag.Data.orbitOpp
#print axioms CharTwo.AffineGroup.Flag.Data.orbitPsi
#print axioms CharTwo.AffineGroup.Flag.Data.orbitAlpha
#print axioms CharTwo.AffineGroup.Flag.Data.t₀
#print axioms CharTwo.AffineGroup.Flag.Data.f
#print axioms CharTwo.AffineGroup.Flag.Data.orbitOppZ_apply
#print axioms CharTwo.AffineGroup.Flag.Data.orbitOppZ_mulVec
#print axioms CharTwo.AffineGroup.Flag.Data.orbitPsi_apply
#print axioms CharTwo.AffineGroup.Flag.Data.orbitAlpha_apply
#print axioms CharTwo.AffineGroup.Flag.Data.orbitPsi_sum
#print axioms CharTwo.AffineGroup.Flag.Data.orbitPsi_single
#print axioms CharTwo.AffineGroup.Flag.Data.orbitOpp_cast

#print axioms CharTwo.OrbitLattice.factor
#print axioms CharTwo.OrbitLattice.rank_field
#print axioms CharTwo.OrbitLattice.rank_mod_two

#print axioms CharTwo.AffineGroup.Flag.Data.orbitOpp_rank
#print axioms CharTwo.AffineGroup.Flag.Data.Expansion.orbit_matrix
#print axioms CharTwo.AffineGroup.Flag.Data.Expansion.orbit_diagonal
#print axioms CharTwo.AffineGroup.Flag.Data.Expansion.orbit_transpose
#print axioms CharTwo.AffineGroup.Flag.Data.Expansion.orbit_rank
#print axioms CharTwo.AffineGroup.Flag.Data.Expansion.orbit_torus_rank

#print axioms CharTwo.OrbitLattice.reduce
#print axioms CharTwo.OrbitLattice.reduce_surjective
#print axioms CharTwo.OrbitLattice.reduce_zero
#print axioms CharTwo.OrbitLattice.reduce_mulVec
#print axioms CharTwo.OrbitLattice.lift_kernel
#print axioms CharTwo.OrbitLattice.rank_sum_iff

#print axioms CharTwo.AffineGroup.Flag.Data.orbitPsi_rank
#print axioms CharTwo.AffineGroup.Flag.Data.orbitAlpha_rank
#print axioms CharTwo.AffineGroup.Flag.Data.Expansion.orbit_cascade_rank
#print axioms CharTwo.AffineGroup.Flag.Data.Expansion.orbit_kernel
#print axioms CharTwo.AffineGroup.Flag.Data.Expansion.orbit_rank_le
#print axioms CharTwo.AffineGroup.Flag.Data.Expansion.orbit_defect
#print axioms CharTwo.AffineGroup.Flag.Data.Expansion.orbit_dimension

#print axioms CharTwo.OrbitLattice.reduceLinear
#print axioms CharTwo.OrbitLattice.reduceLinear_apply
#print axioms CharTwo.OrbitLattice.doubles
#print axioms CharTwo.OrbitLattice.mem_doubles
#print axioms CharTwo.OrbitLattice.index_mul
#print axioms CharTwo.OrbitLattice.reduceEquiv
#print axioms CharTwo.OrbitLattice.reduceEquiv_mk
#print axioms CharTwo.OrbitLattice.doubles_index

#print axioms CharTwo.AffineGroup.Flag.Data.orbitImage
#print axioms CharTwo.AffineGroup.Flag.Data.mem_orbitImage
#print axioms CharTwo.AffineGroup.Flag.Data.orbitImage_map
#print axioms CharTwo.AffineGroup.Flag.Data.doubles_le_orbitImage
#print axioms CharTwo.AffineGroup.Flag.Data.orbit_saturated
#print axioms CharTwo.AffineGroup.Flag.Data.doubles_comap
#print axioms CharTwo.AffineGroup.Flag.Data.gamma_reduction
#print axioms CharTwo.AffineGroup.Flag.Data.orbitOpp_quotient

#print axioms CharTwo.AffineGroup.Flag.Data.orbitReduction
#print axioms CharTwo.AffineGroup.Flag.Data.orbitReduction_apply
#print axioms CharTwo.AffineGroup.Flag.Data.orbitReduction_surjective
#print axioms CharTwo.AffineGroup.Flag.Data.orbitReduction_ker
#print axioms CharTwo.AffineGroup.Flag.Data.orbitReductionEquiv
#print axioms CharTwo.AffineGroup.Flag.Data.orbitReductionEquiv_mk
#print axioms CharTwo.AffineGroup.Flag.Data.orbit_reduced_index
#print axioms CharTwo.AffineGroup.Flag.Data.orbit_index_mul

#print axioms CharTwo.AffineGroup.Flag.Data.InvolutiveLongest.opposition_rank_le
#print axioms CharTwo.AffineGroup.Flag.Data.InvolutiveLongest.orbit_index
#print axioms CharTwo.AffineGroup.Flag.Data.InvolutiveLongest.orbit_finite
#print axioms CharTwo.AffineGroup.Flag.Data.InvolutiveLongest.orbit_subgroup_index
#print axioms CharTwo.AffineGroup.Flag.Data.InvolutiveLongest.orbit_log_index
#print axioms CharTwo.AffineGroup.Flag.Data.InvolutiveLongest.orbit_full_iff
#print axioms CharTwo.AffineGroup.Flag.Data.InvolutiveLongest.orbit_surjective_iff

#print axioms CharTwo.AffineGroup.Flag.Data.orbit_involutive
#print axioms CharTwo.AffineGroup.Flag.Data.orbit_lattice_formula

#print axioms CharTwo.AffineGroup.Isomorphism.Alignment.orbitImage
#print axioms CharTwo.AffineGroup.Isomorphism.Alignment.orbitQuotient
#print axioms CharTwo.AffineGroup.Isomorphism.Alignment.orbitQuotient_mk
#print axioms CharTwo.AffineGroup.Isomorphism.Alignment.orbit_defect

#print axioms CharTwo.AffineGroup.Isomorphism.pullOrbitQuotient
#print axioms CharTwo.AffineGroup.Isomorphism.pullOrbitQuotient_mk
#print axioms CharTwo.AffineGroup.Isomorphism.pullOrbitQuotient_direct
#print axioms CharTwo.AffineGroup.Isomorphism.orbit_invariant

#print axioms CharTwo.AffineGroup.Flag.Data.orbitImage_minus
#print axioms CharTwo.AffineGroup.Flag.Data.orbitOpp_minus
#print axioms CharTwo.AffineGroup.Flag.Data.orbit_minus

#print axioms CharTwo.SL2.orbit_row_zero
#print axioms CharTwo.SL2.orbit_arrow_ranks
#print axioms CharTwo.PGL2.coroot_even
#print axioms CharTwo.PGL2.orbit_column_zero
#print axioms CharTwo.PGL2.orbit_arrow_ranks

#print axioms CharTwo.PGL2.orbitRestriction
#print axioms CharTwo.PGL2.orbitRestriction_apply
#print axioms CharTwo.PGL2.orbitRestriction_range
#print axioms CharTwo.PGL2.orbitPull
#print axioms CharTwo.PGL2.orbitPull_zero
#print axioms CharTwo.PGL2.Matched.orbitRestriction_test
