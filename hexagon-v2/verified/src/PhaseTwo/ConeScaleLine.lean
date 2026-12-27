import PhaseTwo.ConeScaleBase

/-! # The polynomial line through any rational null vector -/
namespace PhaseTwo.LineField
noncomputable section
open CharTwo CharTwo.AffineGroup
open CharTwo.AstraSprint CharTwo.AstraSprint.Lines CharTwo.Extension.Integration
open Polynomial
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 850000
variable {K A : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] {G : AffineGroup K A}

def ray (x : Null G) : G.Cone →ₐ[K] K[X] :=
  scalePoint ((Algebra.ofId K K[X]).comp (atNull x)) X

variable {R : Type} [CommRing R] [Algebra K R] [IsReduced R]

theorem ray_specialize (x : Null G) (t : R) :
    (aeval t).comp (ray x) = scalePoint ((Algebra.ofId K R).comp (atNull x)) t := by
  rw [ray,scale_map,aeval_X]
  have he : (aeval t).comp (Algebra.ofId K K[X]) = Algebra.ofId K R :=
    AlgHom.ext fun c => AlgHom.commutes _ c
  rw [← AlgHom.comp_assoc,he]

theorem ray_ground (x : Null G) (t : K) :
    (aeval t).comp (ray x) = atNull (scale x t) := by
  rw [ray_specialize,← scale_null]
  rfl

theorem ray_one (x : Null G) : (aeval (1 : K)).comp (ray x) = atNull x := by
  rw [ray_specialize,scale_one]
  rfl

variable (red : G.Reductive)
variable (L : Type) [Field L] [Algebra K L] [CharP L 2]

theorem ray_field (x : Null G) (t : L) (b : G.Cone) :
    aeval t (ray x b) =
      atNull (scale (extendNull red L x) t) (G.scalarCone L red.smooth b) := by
  let := (Geometric.reductions (R := L) red).1
  have he : (G.scalarCone_extends L red.smooth).point (atNull (extendNull red L x)) =
      (Algebra.ofId K L).comp (atNull x) := AlgHom.ext (extendNull_apply red L x)
  rw [← AlgHom.comp_apply,ray_specialize,← he,← scale_base red L,scale_null]
  rfl

theorem ray_map (x : Null G) (b : G.Cone) :
    (ray x b).map (algebraMap K L) =
      ray (extendNull red L x) (G.scalarCone L red.smooth b) := by
  let := (Geometric.reductions (R := L) red).1
  let u := mapAlgHom (Algebra.ofId K L)
  have h : u.comp ((Algebra.ofId K K[X]).comp (atNull x)) =
      (G.scalarCone_extends L red.smooth).point
        ((Algebra.ofId L L[X]).comp (atNull (extendNull red L x))) := by
    apply AlgHom.ext
    intro c
    simp only [Scalar.Extends.point_apply,AlgHom.comp_apply,extendNull_apply red L,
      Algebra.ofId_apply,AlgHom.commutes]
    exact IsScalarTower.algebraMap_apply K L L[X] _
  change u (ray x b) = _
  rw [← AlgHom.comp_apply,ray,scale_map,h,← scale_base red L]
  have hu : u X = X := Polynomial.map_X _
  rw [hu]
  rfl

end
end PhaseTwo.LineField
