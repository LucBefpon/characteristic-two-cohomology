import PhaseTwo.OrbitGroundFaceTate
import PhaseTwo.OrbitGroundFaceBaseLift

/-! # Simultaneous scalar compatibility of all the restrictions and canonical sections -/

namespace PhaseTwo.OrbitGroundFace
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.AlgebraAction
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 220000
variable {K A B : Type} [Field K] [CommRing A] [Algebra K A] {G : AffineGroup K A}
    [CommRing B] [Algebra K B]
open Algebra.TensorProduct Orbit
open CharTwo.AstraSprint.Orbit CharTwo.AstraSprint.Lines CharTwo.Extension.Integration
open CharTwo.Extension.TangentAndRees CharTwo.Extension.OrbitGeometry CharTwo.Extension.FaceCartan
open Orbit FrobeniusAction HeightField HeightGraded CohomologyHeight
open CharTwo.Extension.FaceData
variable [CharP K 2] [Algebra.FiniteType K A]
open OrbitField
variable {red : G.Reductive}
    {L : Type} [Field L] [Algebra K L] [CharP L 2] [IsAlgClosed L]
    {x : Null (G.extendField L)}
    {I : Ideal G.Cone} {J : Ideal G.Involutions}
    (c : ConeForm red I x) (g : GroupForm red J x) (f : Forms red I J x)
variable {E D : Type} [Field E] [Algebra K E] [CharP E 2]
    [Field D] [Algebra E D] [CharP D 2] [IsAlgClosed D]
    {y : Null ((G.extendField E).extendField D)}
    (u : ConeForm (red.extendField E) (I.map (G.scalarCone E red.smooth)) y)
    (v : GroupForm (red.extendField E) (J.map (G.scalarI E)) y)
    (t : Forms (red.extendField E) (I.map (G.scalarCone E red.smooth))
      (J.map (G.scalarI E)) y)


theorem group_base : Base (groupHeight g) (groupHeight v) (g.toForm v) :=
  half_height_base red (g.toForm_extends v) (g.toForm_representation v)

theorem groupPolynomial_base (q : ℕ) :
    extendSpace (g.toForm_extends v) (groupPolynomial g q) = groupPolynomial v q := by
  have he : groupPolynomial g q = (G.FirstExtq q).map g.fromExt.toLinearMap :=
    Submodule.ext fun a => groupPolynomial_lift g q a
  have hb : extendSpace (G.scalarExt_extends E) (G.FirstExtq q) =
      (G.extendField E).FirstExtq q := G.extendExt_degree E q
  rw [he,HeightKernel.extend_image (G.scalarExt_extends E) (g.toForm_extends v)
    (p := g.fromExt) (q := v.fromExt) (fun a => (g.toForm_ext v a).symm),hb]
  exact Submodule.ext fun a => (groupPolynomial_lift v q a).symm

theorem groupDegree_base (q : ℕ) :
    extendSpace (group_base g v).extends_theta (groupDegree g q) = groupDegree v q :=
  symbols_base (group_base g v) (groupPolynomial_base g v q)

theorem formGr_base (a : (coneHeight f.cone).Gr) :
    formGr t ((cone_base f.cone t.cone).theta a) =
      (group_base f.group t.group).theta (formGr f a) :=
  (cone_base f.cone t.cone).theta_equiv (group_base f.group t.group)
    (form_forward f) (form_inverse f) (form_forward t) (form_inverse t)
    (fun x => (f.toForm_equiv t x).symm) a

theorem extArrow_base (a : (H red).Gr) :
    extArrow u ((H_base red E).theta a) = (cone_base c u).theta (extArrow c a) :=
  (H_base red E).theta_natural (cone_base c u) (fun x => (c.toForm_ext u x).symm)
    (restrictExt c) (restrictExt u) a

theorem tateArrow_base (a : (T red).Gr) :
    tateArrow v ((T_base red E).theta a) = (group_base g v).theta (tateArrow g a) :=
  (T_base red E).theta_natural (group_base g v) (fun x => (g.toForm_tate v x).symm)
    (restrictTate g) (restrictTate v) a

theorem ext_lift_base (y : (coneHeight c).Gr) :
    (extRetraction u).lift ((cone_base c u).theta y) =
      (H_base red E).theta ((extRetraction c).lift y) :=
  (congrArg (barGr (red.extendField E)) (bar_lift c u y)).trans
    (barGr_scalar red E ((barRetraction c).lift y))

theorem tate_lift_base (y : (groupHeight f.group).Gr) :
    (tateRetraction t).lift ((group_base f.group t.group).theta y) =
      (T_base red E).theta ((tateRetraction f).lift y) :=
  (tateOrdinary f).lift_base (T_base red E).extends_theta (group_base f.group t.group).extends_theta
    ((T_base red E).theta_coaction (G.scalarT_coaction E)
      (tateActions red).onGr (tateActions (red.extendField E)).onGr)
    ((group_base f.group t.group).theta_coaction (f.group.toForm_representation t.group)
      (groupActions f.group).onGr (groupActions t.group).onGr)
    (tateOrdinary t) (T_base red E).grade (group_base f.group t.group).grade
    (tateArrow_base f.group t.group) y

end
end PhaseTwo.OrbitGroundFace
