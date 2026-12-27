import CharTwo.LocalOffzero
import CharTwo.LocalConnected

/-! Kernel dependency audit for the root-point reduction. -/

open CharTwo CharTwo.Local CharTwo.AffineGroup

#print axioms Local.closed_point_dim
#print axioms Local.Squares.through
#print axioms Local.Squares.universal
#print axioms Differential.eval_dimension
#print axioms Differential.eval_universal
#print axioms Local.Squares.kernel_eq
#print axioms Local.Linked.propagate
#print axioms Local.Degeneration.reduced
#print axioms Local.Law.Scaled.equiv
#print axioms Local.Law.Scaled.equiv_piece
#print axioms Restricted.linked_commuting
#print axioms Local.PointInjective.dim
#print axioms Local.ClosedFamily.Full.dense
#print axioms Lattice.exposes
#print axioms Torus.tangent_sq_zero
#print axioms Torus.ad_expansion
#print axioms Torus.root_limit
#print axioms SubgroupVariety.prime
#print axioms Lattice.Cascade.torus_onto
#print axioms Flag.Data.CascadeVector.lies
#print axioms LiesOn.equality
#print axioms OffOrigin.charts
#print axioms Torus.offzero
#print axioms Flag.Data.all_roots
#print axioms Flag.Data.offzero
