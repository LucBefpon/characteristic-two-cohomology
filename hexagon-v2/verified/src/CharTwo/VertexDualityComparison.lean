import CharTwo.VertexDualityCohomology
import CharTwo.VertexDualityUniqueness
import CharTwo.VertexDualityGraded

/-!
# Two equivariant descriptions of the canonical module of Theorem B

The bridge identifies the graded dual of top local cohomology with
ordinary Ext over an equivariant weighted polynomial presentation, using
the free basis of the top exterior power of differentials for the target
coefficient. The full module comparison also induces rational comparisons
in every internal degree. See the companion VertexDualityNotes.md.
-/

open CharTwo.Canonical.Ambient

#print axioms graded_quotient_iff
#print axioms graded_universal
#print axioms Trace.generator
#print axioms ambient_generator
#print axioms presentation
#print axioms exteriorD_universal
#print axioms wedge_universal
#print axioms Volume.wedge_action
#print axioms wedge_homogeneous
#print axioms Linear.volume
#print axioms bridge
#print axioms Bridge.all
#print axioms Normalization.comparison
#print axioms unique_scalar

open CharTwo.AffineGroup.Flag.Data

#print axioms cup_normalization
#print axioms model_polynomial_comparison
#print axioms cup_polynomial_comparison
#print axioms derived_polynomial_comparison
