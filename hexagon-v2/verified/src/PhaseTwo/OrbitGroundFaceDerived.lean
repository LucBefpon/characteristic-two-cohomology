import PhaseTwo.OrbitGroundFaceOrdinary
import PhaseTwo.OrbitGroundFaceTransfer

/-! # Derived Ext restriction and its canonical bigraded section -/

namespace PhaseTwo.OrbitGroundFace
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.AlgebraAction
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 185000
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


open WeightBlock

theorem restrictExt : (H red).Preserves (coneHeight c) c.fromExt :=
  preserves red c.ext_equiv

def extArrow : (H red).Gr →ₐ[K] (coneHeight c).Gr := (restrictExt c).grMap

theorem restrictExt_strict (m : ℤ) :
    ((H red).space m).map c.fromExt.toLinearMap = (coneHeight c).space m := by
  refine transfer_map (f := restrictBar c) (f' := c.fromExt) (e := G.barExt)
    (w := AlgEquiv.refl) (fun _ => rfl) ?_ (fun _ => Iff.rfl) (restrictBar_strict c m)
  intro a
  exact ⟨fun h => (G.barExt.symm_apply_apply a) ▸
    (show G.barExt.symm (G.barExt a) ∈ (BarH red).space m from bar_backward red m _ h),
    bar_forward red m a⟩

omit [CharP K 2] in
theorem homogeneous_ext {C D : Type} [CommRing C] [Algebra K C] [CommRing D] [Algebra K D]
    {U : Increasing K C} {V : Increasing K D} (p q : U.Gr →ₐ[K] V.Gr)
    (ht : ∀ m z, p (U.term m z) = q (U.term m z)) (x : U.Gr) : p x = q x := by
  induction x using U.induction with
  | zero => exact (map_zero p).trans (map_zero q).symm
  | add x y hx hy => rw [map_add,map_add,hx,hy]
  | hom m z => exact ht m z

theorem bar_ext (x : (BarH red).Gr) : extArrow c (barGr red x) = barArrow c x := by
  refine homogeneous_ext (U := BarH red) (V := coneHeight c)
    ((extArrow c).comp (barGr red).toAlgHom) (barArrow c) ?_ x
  intro m z
  refine (congrArg (extArrow c) (barGr_term red m z)).trans ?_
  exact ((restrictExt c).grMap_term m ⟨G.barExt z.val,bar_forward red m _ z.property⟩).trans
    ((restrictBar_preserves c).grMap_term m z).symm

theorem barBigraded (red : G.Reductive) :
    Bigraded (barActions red).grTwist (extActions red).grTwist
      (BarH red).grade (H red).grade (Bdegree red) (Hdegree red) (barGr red) :=
  ⟨(barGr_coaction red).2.2.2,barGr_grade red,barGr_degree red⟩

def extRetraction : Retraction (extActions red).grTwist (coneActions c).grTwist
    (H red).grade (coneHeight c).grade (Hdegree red) (coneDegree c) (extArrow c) :=
  (barRetraction c).transfer (barBigraded red)
    (Bigraded.refl (coneActions c).grTwist (coneHeight c).grade (coneDegree c)) (bar_ext c)

theorem extArrow_equivariant :
    (extActions red).gr.Equivariant (coneActions c).gr (extArrow c) :=
  (actions_equivariant red.smooth (extActions red) (coneActions c)
    (restrictExt c) c.ext_equiv).2.1

def extOrdinary : Retraction (extActions red).gr (coneActions c).gr
    (H red).grade (coneHeight c).grade (Hdegree red) (coneDegree c) (extArrow c) :=
  (extRetraction c).adjust _ _ (extArrow_equivariant c)
    (endomorphisms_eq red (extActions red).grFactor _)

theorem ext_lift (x : (coneHeight c).Gr) :
    (extRetraction c).lift x = barGr red ((barRetraction c).lift x) := rfl

end
end PhaseTwo.OrbitGroundFace
