import CharTwo.LocalLong

/-! Kernel dependency audit for residual operations and the long-root lemma. -/

open CharTwo CharTwo.Local CharTwo.AffineGroup CharTwo.AffineGroup.Flag
open CharTwo.AffineGroup.Flag.Data

#print axioms ToralVariable.normal
#print axioms Law.CentralToral.cohom
#print axioms Law.ZeroExtension.cohom
#print axioms Law.Domain.toral
#print axioms Law.Domain.zero_sum
#print axioms Law.trivial_domain
#print axioms Operator.Intertwines.residue
#print axioms ResidualBound.move
#print axioms RootGroups.RootSpaces.root_bounds
#print axioms Torus.tangent_ad
#print axioms Root.coroot_bracket
#print axioms Root.coroot_square
#print axioms Root.coroot_action
#print axioms Torus.ToralFrame.sum
#print axioms PairTotal.parallel
#print axioms CorootBasis.total
#print axioms CorootBasis.kernel
#print axioms CorootBasis.coroot_nonzero
#print axioms Grade.hit
#print axioms CorootBasis.centralizer
#print axioms CorootBasis.rank_even
#print axioms CorootBasis.rank_odd
#print axioms CorootBasis.odd_cohom
#print axioms CorootBasis.even_cohom
#print axioms Grade.of_longest
#print axioms Grade.dimension
#print axioms CorootBasis.long_bound
