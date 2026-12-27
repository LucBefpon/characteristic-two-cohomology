import CharTwo.SymbolCanonicalRational
import CharTwo.SymbolCanonicalLine
import CharTwo.SymbolCanonicalShift

/-!
# Canonical shift of Theorem B in each equivariantly equivalent algebra

This endpoint requires no theorem-specific hypotheses beyond the
manuscript data. Its specialization is the derived Ext algebra itself.
-/
namespace CharTwo
open Canonical AffineGroup
noncomputable section
set_option autoImplicit false
namespace AffineGroup.Flag.Data
variable {K A R : Type} [Field K] [CharP K 2] [IsAlgClosed K] [CommRing A] [Algebra K A]
  [Algebra.FiniteType K A] {G : AffineGroup K A} {F : G.Flag} (d : F.Data)
  [CommRing R] [Algebra K R] {U : IndexedAlgebra K R ℤ} {Y : G.AlgebraAction R}

theorem model_rational_shift (red : G.Reductive) (e : GradingEquiv G.cupGrading U)
    (h : G.cupAction.Equivariant Y e.e.toAlgHom) :
    ∃ hy : Graded U Y, hy.RationalShift d.D d.D ∧ LowestLine U d.D d.D ∧
      ∀ j : ℤ, e.RationalComparison G.cupAction_graded hy d.D j := by
  have hy := e.graded G.cupAction_graded h
  have hw : G.cupAction_graded.FixedGenerator d.D d.D := (d.both red).2.canonical
  have hd := G.separating_of_smooth red.smooth
  refine ⟨hy,e.rational_shift G.cupAction_graded hy h hw G.cup_part_finite
    (G.cup_part_stable red.smooth) hd,?_,e.rational_comparison G.cupAction_graded hy h hw
      G.cup_part_finite (G.cup_part_stable red.smooth) hd⟩
  let := (d.both red).1.cohomology_ring.domain
  obtain ⟨w,hw,_⟩ := hw
  exact e.lowest G.cupInternal G.cup_zero_scalar hw

theorem derived_rational_shift (red : G.Reductive) :
    G.extAction_graded.RationalShift d.D d.D ∧ LowestLine G.extGrading d.D d.D ∧
      ∀ j : ℤ, G.extCanonicalEquiv.RationalComparison G.cupAction_graded G.extAction_graded d.D j :=
  (d.model_rational_shift red G.extCanonicalEquiv G.bar_to_ext).choose_spec

end AffineGroup.Flag.Data
end

#print axioms Canonical.transport_trans
#print axioms Canonical.transport_left_inv
#print axioms Canonical.transport_d
#print axioms Canonical.transport_action
#print axioms GradingEquiv.irrelevant_eq
#print axioms GradingEquiv.torsion_map
#print axioms GradingEquiv.localEquiv
#print axioms GradingEquiv.localMap_mul
#print axioms GradingEquiv.localMap_action
#print axioms GradingEquiv.omegaEquiv_mul
#print axioms GradingEquiv.omegaEquiv_action
#print axioms GradingEquiv.generates_iff
#print axioms GradingEquiv.equivariant_shift
#print axioms GradingEquiv.rational_shift
#print axioms GradingEquiv.rational_comparison
#print axioms GradingEquiv.lowest
#print axioms Graded.FixedGenerator.arbitrary
#print axioms Graded.FixedGenerator.scheme
#print axioms Graded.RationalShift.fixed
#print axioms AffineGroup.canonicalShift_model
#print axioms AffineGroup.extGrading
#print axioms AffineGroup.extInternal
#print axioms AffineGroup.extAction_graded
#print axioms AffineGroup.extCanonicalShift_iff
#print axioms AffineGroup.extCanonicalShift
#print axioms AffineGroup.ExtCanonicalShift.unique_rational
#print axioms AffineGroup.ExtCanonicalShift.scheme
#print axioms AffineGroup.CanonicalShift.ext_comparison
#print axioms AffineGroup.extCanonicalShift_arbitrary_iff
#print axioms AffineGroup.ExtCanonicalShift.arbitrary
#print axioms AffineGroup.Flag.Data.model_shift
#print axioms AffineGroup.Flag.Data.derived_shift
#print axioms AffineGroup.Flag.Data.model_rational_shift
#print axioms AffineGroup.Flag.Data.derived_rational_shift

end CharTwo
