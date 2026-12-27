import PhaseTwo.OrbitFieldResult
import PhaseTwo.OrbitFieldRational

/-! # The common geometric face controls dimensions over every field -/
namespace PhaseTwo.OrbitField
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.AlgebraAction
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 840000
open CharTwo.AstraSprint.Orbit CharTwo.AstraSprint.Lines CharTwo.Extension.Integration
open CharTwo.Extension.TangentAndRees CharTwo.Extension.OrbitGeometry
open Orbit SquarePair
variable {K A L : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] {G : AffineGroup K A} [Field L] [Algebra K L]
    [CharP L 2] [IsAlgClosed L] {red : G.Reductive} {x : Null (G.extendField L)}
    {I : Ideal G.Cone} {J : Ideal G.Involutions}
open CharTwo.Extension.FaceData
universe u
variable {F : (G.extendField L).Flag} {d : F.Data} {P : Finset F.P}

theorem ConeForm.restriction (c : ConeForm red I x) :
    (G.coneAction red.smooth).lieInvariants.map (Presentation.restriction K I) =
      c.presentation.action.lieInvariants :=
  c.presentation.lie (restriction_and_images (red.extendField L) x).1

theorem GroupForm.restriction (c : GroupForm red J x) :
    (G.involutionAction red.smooth).lieInvariants.map (Presentation.restriction K J) =
      c.presentation.action.lieInvariants :=
  c.presentation.lie (restriction_and_images (red.extendField L) x).2.1

theorem ConeForm.result (c : ConeForm red I x)
    (r : FaceConclusion.{0} (red.extendField L) d P (lieAct (red.extendField L) x)
      (lieU (red.extendField L) x)) :
    Result.{u} (G.coneAction red.smooth) I c.presentation.action (D_J d P) := by
  let : Algebra.FiniteType K G.Cone := Algebra.FiniteType.of_surjective _ G.polyD.restrict_surjective
  exact c.presentation.result c.prime (restriction_and_images (red.extendField L) x).1
    r.ring r.dimension

theorem GroupForm.result (c : GroupForm red J x)
    (r : FaceConclusion.{0} (red.extendField L) d P (groupAction (red.extendField L) x)
      (groupU (red.extendField L) x)) :
    Result.{u} (G.involutionAction red.smooth) J c.presentation.action (D_J d P) := by
  let : Algebra.FiniteType K G.Involutions :=
    Algebra.FiniteType.of_surjective _ (Inversion.restrict_surjective G.σ)
  exact c.presentation.result c.prime (restriction_and_images (red.extendField L) x).2.1
    r.ring r.dimension

structure Face (f : Forms red I J x) (d : F.Data) (P : Finset F.P) : Prop where
  stable : OppositionStable d P
  cone : FaceConclusion.{0} (red.extendField L) d P (lieAct (red.extendField L) x)
      (lieU (red.extendField L) x)
  group : FaceConclusion.{0} (red.extendField L) d P (groupAction (red.extendField L) x)
      (groupU (red.extendField L) x)
  left : Result.{u} (G.coneAction red.smooth) I f.cone.presentation.action (D_J d P)
  right : Result.{u} (G.involutionAction red.smooth) J f.group.presentation.action (D_J d P)

theorem Forms.face (f : Forms red I J x) (d : F.Data) : ∃! P, Face.{u} f d P := by
  obtain ⟨P,⟨hp,a,b⟩,u⟩ := paired_face.{0} (red.extendField L) d x
  exact ⟨P,⟨hp,a,b,f.cone.result a,f.group.result b⟩,
    fun Q h => u Q ⟨h.stable,h.cone,h.group⟩⟩

theorem Forms.dim (f : Forms red I J x) :
    ringKrullDim (G.Cone ⧸ I) = ringKrullDim (G.Involutions ⧸ J) := by
  obtain ⟨F⟩ := flag_existence L _ (red.extendField L)
  obtain ⟨d⟩ := F.data_exists (red.extendField L)
  obtain ⟨_,h,_⟩ := f.face.{0} d
  exact h.left.dimension.trans h.right.dimension.symm

end
end PhaseTwo.OrbitField
