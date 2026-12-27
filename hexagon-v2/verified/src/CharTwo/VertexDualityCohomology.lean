import CharTwo.VertexDualityTransport
import CharTwo.VertexDualityInput

/-!
# The polynomial canonical module for the two rings of Theorem B

This argument starts with a normalization, without invoking the canonical
shift clause. The same verification covers every equivariantly equivalent
graded presentation of the cohomology algebra.
-/
namespace CharTwo.AffineGroup.Flag.Data
noncomputable section
open Canonical Canonical.Ambient
set_option autoImplicit false
variable {K A R : Type} [Field K] [CharP K 2] [IsAlgClosed K] [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] {G : AffineGroup K A} {F : G.Flag} (d : F.Data) (red : G.Reductive)

variable [CommRing R] [Algebra K R] {W : IndexedAlgebra K R ℤ} {Y : G.AlgebraAction R}

include red in
theorem model_polynomial_comparison (u : GradingEquiv G.cupGrading W)
    (h : Graded W Y) (hu : G.cupAction.Equivariant Y u.e.toAlgHom) (N : Internal W) :
    PolynomialComparison h d.D := by
  obtain ⟨P,hD⟩ := d.cup_normalization red
  let := Function.Injective.isDomain u.e.symm u.e.symm.injective
  obtain ⟨hc,hy⟩ := d.adjoint_characters red
  exact (P.transport u).comparison h (G.separating_of_smooth red.smooth) (transport_central hy u hu)
    (u.degree_zero G.cup_zero_scalar) hc N

include red in
theorem cup_polynomial_comparison : PolynomialComparison G.cupAction_graded d.D := by
  obtain ⟨P,hD⟩ := d.cup_normalization red
  obtain ⟨hc,hy⟩ := d.adjoint_characters red
  exact P.comparison G.cupAction_graded (G.separating_of_smooth red.smooth)
    hy G.cup_zero_scalar hc G.cupInternal

include red in
theorem derived_polynomial_comparison : PolynomialComparison G.extAction_graded d.D :=
  d.model_polynomial_comparison red G.extCanonicalEquiv G.extAction_graded G.bar_to_ext G.extInternal

end
end CharTwo.AffineGroup.Flag.Data
