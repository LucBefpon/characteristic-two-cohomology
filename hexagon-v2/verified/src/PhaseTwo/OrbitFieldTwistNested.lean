import PhaseTwo.OrbitFieldTwistStrict
import PhaseTwo.OrbitFieldNatural

/-! # Nested orbit restrictions as twisted representations over arbitrary field extensions -/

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
open Presentation
variable {E D : Type} [Field E] [Algebra K E] [CharP E 2]
    [Field D] [Algebra E D] [CharP D 2] [IsAlgClosed D]
    {y : Null ((G.extendField E).extendField D)}
    (u : ConeForm (red.extendField E) (I.map (G.scalarCone E red.smooth)) y)
    (v : GroupForm (red.extendField E) (J.map (G.scalarI E)) y)
    (t : Forms (red.extendField E) (I.map (G.scalarCone E red.smooth))
      (J.map (G.scalarI E)) y)
open CharTwo.Symbol CharTwo.ExtensionA204.FaceAndDoubleRees HeightField
variable {M : Type} [Field M] [Algebra K M] [CharP M 2] [IsAlgClosed M]
    {z : Null (G.extendField M)} {U : Ideal G.Cone} {V : Ideal G.Involutions}
    (k : Forms red U V z) (h : I ≤ U)
variable {N : Type} [Field N] [Algebra E N] [CharP N 2] [IsAlgClosed N]
    {z' : Null ((G.extendField E).extendField N)}
    (w : Forms (red.extendField E) (U.map (G.scalarCone E red.smooth))
      (V.map (G.scalarI E)) z')


theorem Forms.coneRes_twist :
    f.cone.twist.Equivariant k.cone.twist (f.coneRes k h) :=
  (FrobeniusAction.equivariant_iff red.smooth f.cone.factor k.cone.factor _).mpr
    (f.coneRes_equivariant k h)

theorem Forms.groupRes_twist :
    f.group.twist.Equivariant k.group.twist (f.groupRes k h) :=
  (FrobeniusAction.equivariant_iff red.smooth f.group.factor k.group.factor _).mpr
    (f.groupRes_equivariant k h)

theorem Forms.grRes_twist :
    f.group.gradeTwist.Equivariant k.group.gradeTwist (f.grRes k h) :=
  (FrobeniusAction.equivariant_iff red.smooth f.group.grade_factor k.group.grade_factor _).mpr
    (f.grRes_rational k h f.group.induced k.group.induced)

theorem Forms.coneRes_toForm (a : f.cone.ring) :
    k.cone.toForm w.cone (f.coneRes k h a) =
      t.coneRes w (Ideal.map_mono h) (f.cone.toForm t.cone a) := by
  obtain ⟨b,rfl⟩ := f.cone.onto a
  rw [f.coneRes_ext,ConeForm.toForm_ext,ConeForm.toForm_ext,t.coneRes_ext]

theorem Forms.groupRes_toForm (a : f.group.ring) :
    k.group.toForm w.group (f.groupRes k h a) =
      t.groupRes w (Ideal.map_mono h) (f.group.toForm t.group a) := by
  obtain ⟨b,rfl⟩ := f.group.tate_onto a
  rw [f.groupRes_tate,GroupForm.toForm_tate,GroupForm.toForm_tate,t.groupRes_tate]

theorem Forms.grRes_toGr (a : Gr f.group.filtration) :
    k.group.toGr w.group (f.grRes k h a) =
      t.grRes w (Ideal.map_mono h) (f.group.toGr t.group a) := by
  obtain ⟨b,rfl⟩ := f.group.fromGr_surj a
  rw [f.grRes_gr,GroupForm.toGr_gr,GroupForm.toGr_gr,t.grRes_gr]

end
end PhaseTwo.OrbitField
