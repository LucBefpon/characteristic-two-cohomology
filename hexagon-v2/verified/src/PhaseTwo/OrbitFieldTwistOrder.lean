import PhaseTwo.OrbitFieldTwistGraded
import PhaseTwo.OrbitFieldSymbolAction
import PhaseTwo.FrobeniusActionDiagramField

/-! # The actual action induced on the associated graded factors through Frobenius -/

namespace PhaseTwo.OrbitField
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.AlgebraAction
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 820000
variable {K A B : Type} [Field K] [CommRing A] [Algebra K A] {G : AffineGroup K A}
    [CommRing B] [Algebra K B]
open Algebra.TensorProduct Orbit
open CharTwo.AstraSprint.Orbit CharTwo.AstraSprint.Lines CharTwo.Extension.Integration
open CharTwo.Extension.TangentAndRees CharTwo.Extension.OrbitGeometry
open Orbit FrobeniusAction
variable [CharP K 2] [Algebra.FiniteType K A] {red : G.Reductive}
    {L : Type} [Field L] [Algebra K L] [CharP L 2] [IsAlgClosed L]
    {x : Null (G.extendField L)}
    {I : Ideal G.Cone} {J : Ideal G.Involutions}
    (c : ConeForm red I x) (g : GroupForm red J x) (f : Forms red I J x)
open CharTwo.Symbol CharTwo.ExtensionA204.FaceAndDoubleRees


def GroupForm.gradeRep : G.AlgebraAction (Gr g.filtration) := (order_action g.pair).choose

theorem GroupForm.induced : InducedOrder g g.gradeRep := (order_action g.pair).choose_spec.1

theorem GroupForm.fromGr_equivariant :
    red.comparisonActions.graded.Equivariant g.gradeRep g.fromGr :=
  (order_action g.pair).choose_spec.2.2 _ red.comparisonActions.induced

theorem Forms.symbols_rational :
    RationalIso f.group.gradeRep f.cone.representation f.symbols := by
  have he := (order_action f).choose_spec
  rw [equal_of_coaction (f.group.induced.unique he.1)]
  exact he.2.1

def GroupForm.gradeTwist : G.frobeniusTwist.AlgebraAction (Gr g.filtration) :=
  (quotient_twist red.smooth g.fromGr_surj g.fromGr_equivariant
    (graded_factor red)).exists.choose

theorem GroupForm.grade_factor : g.gradeRep.Over g.gradeTwist G.relativeFrobenius
    (AlgHom.id K (Gr g.filtration)) :=
  (quotient_twist red.smooth g.fromGr_surj g.fromGr_equivariant
    (graded_factor red)).exists.choose_spec

theorem GroupForm.twist_gr : (graded red).Equivariant g.gradeTwist g.fromGr :=
  (FrobeniusAction.equivariant_iff red.smooth (graded_factor red) g.grade_factor _).mpr
    g.fromGr_equivariant

theorem Forms.twist_symbols : RationalIso f.group.gradeTwist f.cone.twist f.symbols :=
  rationalIso_of_equivariant
    ((FrobeniusAction.equivariant_iff red.smooth f.group.grade_factor f.cone.factor _).mpr
      f.symbols_rational.forward)

theorem GroupForm.twist_order (q : ℕ) (b : g.ring) (hb : b ∈ g.filtration q)
    (u : G.frobeniusTwist.Dual) : g.twist.rep.action u b ∈ g.filtration q := by
  obtain ⟨a,rfl⟩ := G.relativeFrobenius.dual_surjective (G.relativeFrobenius_injective red.smooth) u
  rw [dual_action g.factor]
  exact order_stable g q b hb a

theorem GroupForm.twist_term (q : ℕ) (b : g.ring) (hb : b ∈ g.filtration q)
    (u : G.frobeniusTwist.Dual) :
    g.gradeTwist.rep.action u (term g.filtration q b hb) =
      term g.filtration q _ (g.twist_order q b hb u) := by
  obtain ⟨a,rfl⟩ := G.relativeFrobenius.dual_surjective (G.relativeFrobenius_injective red.smooth) u
  rw [dual_action g.grade_factor,g.induced]
  exact term_congr _ (dual_action g.factor a b).symm

end
end PhaseTwo.OrbitField
