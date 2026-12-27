import PhaseTwo.CoverRegularBase

/-!
# The multiplicative family on the reduction

Each field specialization is the inverse on points of the semilinear
lift. Equality on these specializations detects all equations on the
reduction, including multiplicativity.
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

variable [Normal K L] [IsAlgClosed L] [CharP L 2]
    [Algebra.FiniteType K A] [Algebra.FiniteType L B]

theorem family_residue (hπ : SchemeCover π) (t : ∀ σ : L ≃ₐ[K] L, Lift π σ) :
    ∃ f : Y.Point L →* Y.Point (DoubleReduction K L),
      Family (points Y) ((reduceDouble K L).toRingHom.comp (rightScalar K L)) f ∧
      (∀ x, π.point (f x) = Point.extend (reduceDouble K L) (baseFamily π x)) ∧
      ∀ σ x, Point.extend (residue σ) (f x) = (t σ).points.symm x := by
  choose u hu he using residual_coordinates hπ t
  let a (x : Y.Point L) : B →ₐ[L] DoubleReduction K L := {
    toFun b := u b x
    map_zero' := residue_ext (fun σ => by rw [he,map_zero,map_zero])
    map_one' := residue_ext (fun σ => by rw [he,map_one,map_one])
    map_add' b c := residue_ext (fun σ => by rw [he,map_add,map_add,he,he])
    map_mul' b c := residue_ext (fun σ => by rw [he,map_mul,map_mul,he,he])
    commutes' l := residue_ext (fun σ => by rw [he,AlgHom.commutes,AlgHom.commutes]) }
  let v : Y.Point L → Y.Point (DoubleReduction K L) := fun x => ⟨a x⟩
  have hv (σ) (x) : Point.extend (residue σ) (v x) = (t σ).points.symm x :=
    Point.ext (AlgHom.ext fun b => he b σ x)
  let f : Y.Point L →* Y.Point (DoubleReduction K L) := {
    toFun := v
    map_one' := residue_point_ext fun σ => by rw [hv,map_one,map_one]
    map_mul' x y := residue_point_ext fun σ => by rw [hv,map_mul,map_mul,hv,hv] }
  refine ⟨f,hu,fun x => residue_point_ext fun σ => ?_,hv⟩
  change π.point (Point.extend (residue σ) (v x)) = _
  rw [hv,baseFamily_residue (t σ)]

end
end PhaseTwo.CoverField
