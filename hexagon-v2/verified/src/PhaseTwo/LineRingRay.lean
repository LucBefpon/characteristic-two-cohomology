import PhaseTwo.LineRingEval

/-! # Scaling an arbitrary family of null vectors by the polynomial variable -/
namespace PhaseTwo.LineRing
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

theorem polynomial_reduced (R : Type) [CommRing R] [IsReduced R] : IsReduced R[X] := by
  constructor
  intro p hp
  ext i
  rw [coeff_zero]
  exact IsReduced.eq_zero _ (Polynomial.isNilpotent_iff.mp hp i)

attribute [local instance] polynomial_reduced

def universalRay (G : AffineGroup K A) : G.Cone →ₐ[K] G.Cone[X] :=
  letI := G.polyD.cone_reduced
  LineField.scalePoint (G := G) (CAlgHom (R := K) (A := G.Cone)) X

def ray (p : G.Cone →ₐ[K] R) : G.Cone →ₐ[K] R[X] :=
  (mapAlgHom p).comp (universalRay G)

variable (p : G.Cone →ₐ[K] R)

theorem ray_map (v : R →ₐ[K] S) :
    (mapAlgHom v).comp (ray p) = ray (v.comp p) := by
  apply AlgHom.ext
  intro a
  change ((universalRay G a).map p.toRingHom).map v.toRingHom =
    (universalRay G a).map (v.comp p).toRingHom
  rw [Polynomial.map_map]
  rfl

theorem ray_vector (a : A) :
    G.vector ((ray p).comp G.polyD.restrict) a =
      X * C (G.vector (p.comp G.polyD.restrict) a) := by
  let := G.polyD.cone_reduced
  have h := LineField.scalePoint_vector (G := G) (CAlgHom (R := K) (A := G.Cone)) X
  change G.vector ((universalRay G).comp G.polyD.restrict) = _ at h
  rw [ray,AlgHom.comp_assoc,G.vector_comp,h,LinearMap.comp_apply,LinearMap.smul_apply,
    smul_eq_mul,AlgHom.toLinearMap_apply,map_mul]
  change (X : G.Cone[X]).map p.toRingHom *
    (C (G.vector G.polyD.restrict a)).map p.toRingHom = _
  rw [Polynomial.map_X,Polynomial.map_C]
  rfl

theorem ray_sample_vector (v : R →ₐ[K] S) (t : S) (a : A) :
    G.vector (((sample v t).comp (ray p)).comp G.polyD.restrict) a =
      t * v (G.vector (p.comp G.polyD.restrict) a) := by
  rw [AlgHom.comp_assoc,G.vector_comp,LinearMap.comp_apply,ray_vector,AlgHom.toLinearMap_apply,
    map_mul,sample_X,sample_C]

theorem ray_reduced [IsReduced R] :
    ray p = LineField.scalePoint (CAlgHom.comp p) X := by
  let := G.polyD.cone_reduced
  unfold ray universalRay
  rw [LineField.scale_map]
  have h : (mapAlgHom p).comp CAlgHom = CAlgHom.comp p :=
    AlgHom.ext fun _ => Polynomial.map_C _
  rw [h,show mapAlgHom p X = X from Polynomial.map_X _]

theorem ray_sample [IsReduced S] (v : R →ₐ[K] S) (t : S) :
    (sample v t).comp (ray p) = LineField.scalePoint (v.comp p) t := by
  apply G.conePoints.injective
  apply Subtype.ext
  apply LinearMap.ext
  intro a
  change G.vector (((sample v t).comp (ray p)).comp G.polyD.restrict) a =
    G.vector ((LineField.scalePoint _ _).comp G.polyD.restrict) a
  rw [ray_sample_vector,LineField.scalePoint_vector]
  rfl

theorem ray_one :
    (sample (AlgHom.id K R) 1).comp (ray p) = p := by
  let := G.polyD.cone_reduced
  have he : ray (AlgHom.id K G.Cone) = universalRay G := by
    rw [ray_reduced,AlgHom.comp_id]
    rfl
  have h : (sample (AlgHom.id K G.Cone) 1).comp (universalRay G) = AlgHom.id K G.Cone := by
    rw [← he,ray_sample,LineField.scale_one,AlgHom.comp_id]
  rw [ray,← AlgHom.comp_assoc,change_sample,AlgHom.id_comp]
  have e := sample_comp (AlgHom.id K G.Cone) p 1
  rw [AlgHom.comp_id,map_one] at e
  rw [← e,AlgHom.comp_assoc,h,AlgHom.comp_id]

end
end PhaseTwo.LineRing
