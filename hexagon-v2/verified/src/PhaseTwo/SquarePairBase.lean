import PhaseTwo.SquarePairClosed
import PhaseTwo.FieldTest
import CharTwo.GeoBase

/-! # Pointwise compatibility of the correspondence with all field extensions -/
namespace PhaseTwo.SquarePair
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.Extension.TangentAndRees
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 750000
open CharTwo.AstraSprint.Lines CharTwo.Extension.Integration
open CharTwo.PhaseTwo.AC
variable {K A : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] {G : AffineGroup K A} (red : G.Reductive)
variable (L : Type) [Field L] [Algebra K L] [CharP L 2]
variable {R : Type} [CommRing R] [Algebra L R] [Algebra K R] [IsScalarTower K L R]
variable [IsReduced (L ⊗[K] G.Cone)] [IsReduced (L ⊗[K] G.Involutions)]

theorem paired_base (x : (G.extendField L).Cone →ₐ[L] R)
    (y : (G.extendField L).Involutions →ₐ[L] R) :
    Paired (red.extendField L) x y ↔
    Paired red ((G.scalarCone_extends L red.smooth).point x) ((G.scalarI_extends L).point y) := by
  constructor
  · intro h a
    rw [Scalar.Extends.point_apply,Scalar.Extends.point_apply,cone_field,group_field]
    exact h _
  · intro h
    suffices e : x.comp (onCone (red.extendField L)) = y.comp (onGroup (red.extendField L)) from
      fun a => DFunLike.congr_fun e a
    apply FieldTest.ext (G.scalarExt_extends L)
    intro a
    rw [AlgHom.comp_apply,AlgHom.comp_apply,← cone_field red,← group_field red]
    exact h a

theorem paired_lift (x : G.Cone →ₐ[K] R) (y : G.Involutions →ₐ[K] R) :
    Paired (red.extendField L) (FieldTest.lift (G.scalarCone_extends L red.smooth) x)
        (FieldTest.lift (G.scalarI_extends L) y) ↔ Paired red x y := by
  rw [paired_base]
  have h {B C : Type} [CommRing B] [Algebra K B] [CommRing C] [Algebra L C] {j : B →+* C}
      (k : Scalar.Extends K L j) (p : B →ₐ[K] R) : k.point (FieldTest.lift k p) = p :=
    (FieldTest.points k).symm_apply_apply p
  rw [h,h]

theorem paired_geometric [IsAlgClosed L] (x : Null (G.extendField L)) :
    Paired red ((G.scalarCone_extends L red.smooth).point (coneEval x.val x.property))
      ((G.scalarI_extends L).point (involutionEval (expPoint (red.extendField L) x).val
        (expPoint (red.extendField L) x).property)) :=
  (paired_base red L _ _).mp (exponential (red.extendField L) x)

theorem points_base [IsReduced R] [PerfectRing R 2] (x : (G.extendField L).Cone →ₐ[L] R) :
    points red R ((G.scalarCone_extends L red.smooth).point x) =
      (G.scalarI_extends L).point (points (red.extendField L) R x) :=
  (points_iff red _ _).mpr ((paired_base red L _ _).mp (paired (red.extendField L) x))

end
end PhaseTwo.SquarePair
