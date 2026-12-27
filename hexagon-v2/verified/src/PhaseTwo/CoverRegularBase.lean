import PhaseTwo.CoverResidual

/-!
# The base family on the double tensor product

First apply the covering map to a parameter point. Regard the
result as a point over the ground field, extend its scalars by
the right embedding, and recover the point for the changed target
using the left embedding.
-/
namespace PhaseTwo.CoverField
noncomputable section
open CharTwo CharTwo.AffineGroup CoverTwist DerivedCover
open scoped TensorProduct
open Algebra.TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 750000

variable {K L : Type} [Field K] [Field L] [Algebra K L]
    {A B : Type} [CommRing A] [Algebra K A] [CommRing B] [Algebra L B]
    [Algebra K B] [IsScalarTower K L B]
    {H : AffineGroup K A} {Y : AffineGroup L B}
    {π : Y.Hom (H.extendField L)} {σ τ : L ≃ₐ[K] L}

open _root_.PhaseTwo.RegularLift

def baseFamily (π : Y.Hom (H.extendField L)) :
    Y.Point L →* (H.extendField L).Point (L ⊗[K] L) :=
  (H.restrictPoint L (L ⊗[K] L)).symm.toMonoidHom.comp
    ((Point.extend (includeRight : L →ₐ[K] L ⊗[K] L)).comp
      ((H.restrictPoint L L).toMonoidHom.comp π.point))

theorem baseFamily_eval (π : Y.Hom (H.extendField L)) (x : Y.Point L) (a : L ⊗[K] A) :
    (baseFamily π x).eval a = sample K x (changed π a) := by
  induction a using TensorProduct.inductionOn with
  | add r s hr hs => rw [map_add,map_add,map_add,hr,hs]
  | tmul l a =>
    change ((H.restrictPoint L (L ⊗[K] L)).symm
      (Point.extend (includeRight : L →ₐ[K] L ⊗[K] L)
        (H.restrictPoint L L (π.point x)))).eval (l ⊗ₜ[K] a) = _
    rw [H.restrictPoint_symm_eval,Point.extend_eval,includeRight_apply,H.restrictPoint_eval,
      Hom.point_eval,changed_tmul,sample_tmul,Algebra.TensorProduct.algebraMap_apply,
      tmul_mul_tmul,mul_one,one_mul,Algebra.algebraMap_self_apply]

theorem baseFamily_regular (π : Y.Hom (H.extendField L)) :
    Family (points Y) (rightScalar K L) (baseFamily π) := by
  intro a
  simp only [baseFamily_eval]
  exact sample_mem Y _

theorem baseFamily_residue (t : Lift π σ) (x : Y.Point L) :
    Point.extend (residue σ) (Point.extend (reduceDouble K L) (baseFamily π x)) =
      π.point (t.points.symm x) := by
  apply Point.ext
  apply AlgHom.ext
  intro a
  rw [Point.extend_eval,Point.extend_eval,baseFamily_eval,residue_sample,changed_eval t,Hom.point_eval]
  apply σ.injective
  rw [σ.apply_symm_apply,← t.eval,t.points.apply_symm_apply]

end
end PhaseTwo.CoverField
