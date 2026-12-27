import PhaseTwo.IntegrationCoverEquivariant

/-! # The lifted group action commutes with every field extension -/
namespace PhaseTwo.IntegrationCover
noncomputable section
open CharTwo CharTwo.AffineGroup
open CharTwo.AstraSprint CharTwo.AstraSprint.Lines CharTwo.Extension.Integration
open Polynomial
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 850000
open SquarePair
variable {K R S T : Type} [Field K] [CommRing R] [Algebra K R] [CommRing S] [Algebra K S]
    [CommRing T] [Algebra K T]
variable {A : Type} [CommRing A] [Algebra K A] {G : AffineGroup K A} [CharP K 2] [Algebra.FiniteType K A]
attribute [local instance] LineRing.polynomial_reduced
variable (red : G.Reductive)
variable (L : Type) [Field L] [Algebra K L] [CharP L 2]
variable [Algebra K (Coord (red.extendField L))] [IsScalarTower K L (Coord (red.extendField L))]
open Algebra.TensorProduct CharTwo.AffineGroup.AlgebraAction

theorem scalar_reduced [Algebra L R] [IsScalarTower K L R] [IsReduced R]
    (p : Coord (red.extendField L) →ₐ[L] R) (g : (G.extendField L).Point R) :
    (scalar_extends red L).point ((action (red.extendField L)).point p g) =
      (action red).point ((scalar_extends red L).point p) (G.restrictPoint L R g) := by
  let := (Geometric.reductions (R := L) red).1
  have e (u : Coord (red.extendField L) →ₐ[L] R) :
      ((scalar_extends red L).point u).comp (projection red) =
        (G.scalarCone_extends L red.smooth).point (u.comp (projection (red.extendField L))) :=
    AlgHom.ext fun a => congrArg u (scalar_projection red L a)
  apply unique red
  rw [e,projection_equivariant,projection_equivariant,e,G.scalarCone_point]

theorem scalar_specialize [Algebra L R] [IsScalarTower K L R]
    [Algebra L S] [IsScalarTower K L S] [IsReduced R]
    (p : Coord (red.extendField L) →ₐ[L] R) (g : (G.extendField L).Point R)
    (v : R →ₐ[L] S) :
    (scalar_extends red L).point ((action (red.extendField L)).point (v.comp p) (Point.extend v g)) =
      (action red).point ((scalar_extends red L).point (v.comp p))
        (G.restrictPoint L S (Point.extend v g)) := by
  have h := congrArg (AlgHom.comp (v.restrictScalars K)) (scalar_reduced red L p g)
  rw [point_extend] at h
  rw [← point_extend]
  exact h

theorem scalar_compatible :
    FieldTest.Compatible (scalar_extends red L) (action red) (action (red.extendField L)) := by
  intro R _ _ _ _ p g
  let D := Coord (red.extendField L) ⊗[L] (L ⊗[K] A)
  let := (red.extendField L).domain
  let : IsReduced D := reduced_tensor (red.extendField L) _
  let := Algebra.compHom D (algebraMap K L)
  let := IsScalarTower.of_compHom K L D
  let v := productMap p g.eval
  have hp : v.comp (left (red.extendField L)) = p := AlgHom.ext (product_left p g.eval)
  have hg : Point.extend v (element (red.extendField L)) = g :=
    Point.ext (AlgHom.ext (product_right p g.eval))
  have he := scalar_specialize red L (R := D) (left (red.extendField L))
    (element (red.extendField L)) v
  rw [hp,hg] at he
  exact he

end
end PhaseTwo.IntegrationCover
