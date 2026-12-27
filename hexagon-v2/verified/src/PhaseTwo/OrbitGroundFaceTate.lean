import PhaseTwo.OrbitGroundFaceDerived
import PhaseTwo.OrbitGroundFaceGroup

/-! # Canonical Tate section and simultaneous restriction to paired orbit forms -/

namespace PhaseTwo.OrbitGroundFace
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.AlgebraAction
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 208000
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

theorem form_bigraded :
    Bigraded (coneActions f.cone).grTwist (groupActions f.group).grTwist
      (coneHeight f.cone).grade (groupHeight f.group).grade (coneDegree f.cone)
      (groupDegree f.group) (formGr f) :=
  ⟨(actions_iso red.smooth (coneActions f.cone) (groupActions f.group)
    (form_forward f) (form_inverse f) f.rational).2.2.2, formGr_grade f,formGr_degree f⟩

theorem form_ordinary :
    Bigraded (coneActions f.cone).gr (groupActions f.group).gr
      (coneHeight f.cone).grade (groupHeight f.group).grade (coneDegree f.cone)
      (groupDegree f.group) (formGr f) :=
  ⟨(actions_iso red.smooth (coneActions f.cone) (groupActions f.group)
    (form_forward f) (form_inverse f) f.rational).2.1, formGr_grade f,formGr_degree f⟩

theorem restrictTate : (T red).Preserves (groupHeight g) g.fromTate :=
  preserves red g.tate_equiv

def tateArrow : (T red).Gr →ₐ[K] (groupHeight g).Gr := (restrictTate g).grMap

theorem restrictTate_strict (m : ℤ) :
    ((T red).space m).map f.group.fromTate.toLinearMap = (groupHeight f.group).space m := by
  refine transfer_map (f := f.cone.fromExt) (f' := f.group.fromTate) (e := splitting red)
    (w := f.equiv) (fun x => (f.equiv_spec x).symm) ?_ (equiv_height f m)
    (restrictExt_strict f.cone m)
  intro a
  exact ⟨fun h => ((splitting red).symm_apply_apply a) ▸
    (show (splitting red).symm (splitting red a) ∈ (H red).space m from backward red m _ h),
    forward red m a⟩

theorem ext_tate (x : (H red).Gr) :
    tateArrow f.group (splitGr red x) = formGr f (extArrow f.cone x) := by
  refine homogeneous_ext (U := H red) (V := groupHeight f.group)
    ((tateArrow f.group).comp (splitGr red).toAlgHom)
    ((formGr f).toAlgHom.comp (extArrow f.cone)) ?_ x
  intro m z
  refine (congrArg (tateArrow f.group) (splitGr_term red m z)).trans ?_
  refine ((restrictTate f.group).grMap_term m ⟨splitting red z.val,forward red m _ z.property⟩).trans ?_
  refine Eq.trans ?_ (congrArg (formGr f) ((restrictExt f.cone).grMap_term m z).symm)
  rw [formGr_term]
  exact congrArg ((groupHeight f.group).term m) (Subtype.ext (f.equiv_spec z.val).symm)

theorem splitBigraded (red : G.Reductive) :
    Bigraded (extActions red).grTwist (tateActions red).grTwist
      (H red).grade (T red).grade (Hdegree red) (Tdegree red) (splitGr red) :=
  ⟨(splitGr_coaction red).2.2.2,splitGr_grade red,splitGr_degree red⟩

def tateRetraction : Retraction (tateActions red).grTwist (groupActions f.group).grTwist
    (T red).grade (groupHeight f.group).grade (Tdegree red) (groupDegree f.group)
    (tateArrow f.group) :=
  (extRetraction f.cone).transfer (splitBigraded red) (form_bigraded f) (ext_tate f)

theorem tate_lift (x : (coneHeight f.cone).Gr) :
    (tateRetraction f).lift (formGr f x) = splitGr red ((extRetraction f.cone).lift x) :=
  (extRetraction f.cone).transfer_lift (splitBigraded red) (form_bigraded f) (ext_tate f)
    (tateRetraction f) x

theorem tateArrow_equivariant :
    (tateActions red).gr.Equivariant (groupActions g).gr (tateArrow g) :=
  (actions_equivariant red.smooth (tateActions red) (groupActions g)
    (restrictTate g) g.tate_equiv).2.1

def tateOrdinary : Retraction (tateActions red).gr (groupActions f.group).gr
    (T red).grade (groupHeight f.group).grade (Tdegree red) (groupDegree f.group)
    (tateArrow f.group) :=
  (tateRetraction f).adjust _ _ (tateArrow_equivariant f.group)
    (endomorphisms_eq red (tateActions red).grFactor _)

theorem groupCanonical :
    Canonical (groupActions g).gr (groupHeight g).grade (groupDegree g) :=
  (tateOrdinary g.pair).canonical (theoremB_orbit red).tate

end
end PhaseTwo.OrbitGroundFace
