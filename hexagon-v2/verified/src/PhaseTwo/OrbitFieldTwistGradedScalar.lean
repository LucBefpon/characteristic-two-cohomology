import PhaseTwo.OrbitFieldTwistStrict
import PhaseTwo.COrderAction

/-! # The twisted symbol action under any geometric presentation -/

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


section Closed
variable [IsAlgClosed K] (r : G.Reductive) (z : Null G)

def ordinaryGrade : G.AlgebraAction (Gr (orderAtOne r z)) := (Orbit.order_action r z).choose

theorem ordinaryGrade_induced : Orbit.InducedOrder r z (ordinaryGrade r z) :=
  (Orbit.order_action r z).choose_spec.1

def geometricGrade : G.frobeniusTwist.AlgebraAction (Gr (orderAtOne r z)) :=
  (geometricCone r z).alongEquiv (actualSymbols r z)

theorem geometricGrade_factor : (ordinaryGrade r z).Over (geometricGrade r z)
    G.relativeFrobenius (AlgHom.id K _) :=
  along_factor (actualSymbols r z) (Orbit.order_action r z).choose_spec.2.1.forward
    (geometricCone_factor r z)

theorem geometricGrade_gr :
    (graded r).Equivariant (geometricGrade r z) (Orbit.fromGr r z) :=
  (FrobeniusAction.equivariant_iff r.smooth (graded_factor r)
    (geometricGrade_factor r z) _).mpr
    ((Orbit.order_action r z).choose_spec.2.2 _ r.comparisonActions.induced)

theorem geometric_symbols :
    RationalIso (geometricGrade r z) (geometricCone r z) (actualSymbols r z) :=
  rationalIso_of_equivariant <|
    (FrobeniusAction.equivariant_iff r.smooth (geometricGrade_factor r z)
      (geometricCone_factor r z) _).mpr (Orbit.order_action r z).choose_spec.2.1.forward

end Closed

theorem GroupForm.gradeTwist_scalar (a : Gr g.filtration) :
    (geometricGrade (red.extendField L) x).ρ (g.scalarGr a) =
      FrobeniusAction.change (G := G) red.smooth g.graded_extends (g.gradeTwist.ρ a) :=
  quotient_change red.smooth (G.scalarGrT_extends L) g.graded_extends
    g.fromGr_surj g.twist_gr (geometricGrade_gr (red.extendField L) x)
    g.scalarGr_natural (graded_change L red) a

theorem GroupForm.gradeRep_scalar (a : Gr g.filtration) :
    (ordinaryGrade (red.extendField L) x).ρ (g.scalarGr a) =
      g.graded_extends.coactionMap A (g.gradeRep.ρ a) :=
  (change_iff red.smooth g.graded_extends g.grade_factor
    (geometricGrade_factor (red.extendField L) x)).mp g.gradeTwist_scalar a

theorem GroupForm.grade_base (q : ℕ) :
    HeightField.extendSpace g.graded_extends (grade K g.filtration q) =
      grade L (orderAtOne (red.extendField L) x) q := by
  have he : grade K g.filtration q = (grade K G.F q).map g.fromGr.toLinearMap :=
    Submodule.ext fun a => g.fromGr_strict q a
  have hb : HeightField.extendSpace (G.scalarGrT_extends L) (grade K G.F q) =
      grade L (G.extendField L).F q := BarFunctor.extendGrT_degree L G q
  rw [he,HeightKernel.extend_image (G.scalarGrT_extends L) g.graded_extends
    (p := g.fromGr) (q := Orbit.fromGr (red.extendField L) x) (fun a => (g.scalarGr_natural a).symm),
    hb]
  exact Submodule.ext fun a => (Orbit.fromGr_strict _ _ q a).symm

end
end PhaseTwo.OrbitField
