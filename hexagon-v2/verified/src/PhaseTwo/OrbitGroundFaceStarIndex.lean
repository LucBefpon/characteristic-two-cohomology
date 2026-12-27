import PhaseTwo.OrbitGroundFaceAlign
import PhaseTwo.OrbitGroundFaceStar

/-! # The actual set of simple roots and the absolute stabilizer-field formula -/

namespace PhaseTwo.OrbitGroundFace
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.AlgebraAction
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 820000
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
variable {E D : Type} [Field E] [Algebra K E] [CharP E 2]
    [Field D] [Algebra E D] [CharP D 2] [IsAlgClosed D]
    {y : Null ((G.extendField E).extendField D)}
    (u : ConeForm (red.extendField E) (I.map (G.scalarCone E red.smooth)) y)
    (t : Forms (red.extendField E) (I.map (G.scalarCone E red.smooth))
      (J.map (G.scalarI E)) y)
open WeightBlock GroundSection
variable {F : ((G.extendField E).extendField D).Flag} (d : F.Data)
    {σ : (splitTorus E F.rank).Hom (G.extendField E).frobeniusTwist}
    (hs : UpperField.Matches F σ) (p : GroundSection.Presentations (red.extendField E) d)
    {P : Finset F.P} (h : OrbitField.Face.{0} t d P)
variable [Algebra K D] [IsScalarTower K E D]
open CartanStar


variable [Normal K E]

include f h hs in
theorem face_index (γ : D ≃ₐ[K] D) (a : F.P) :
    based red F γ a ∈ P ↔ a ∈ P := by
  let r := (red.extendField E).extendField D
  obtain ⟨g,⟨c⟩⟩ := Isomorphism.inner_alignment r ((move G E γ).flag F) F
  have he := face_based f t d hs h γ
  rw [based_eq red F c] at he ⊢
  exact (align_face r (move G E γ) c d h.stable h.stable).mp he a

theorem absolute_field (i : d.Λ) (z : E) :
    z ∈ ((barChart red p).system red hs).field i ↔
    ∀ γ : D ≃ₐ[K] D, based red F γ i.val = i.val → γ (algebraMap E D z) = algebraMap E D z := by
  rw [GaloisBlock.System.mem_field]
  constructor
  · intro he γ hg
    have hm := (restrict_stabilizer (barChart red p) red hs γ i).mpr hg
    rw [← γ.restrictNormal_commutes E,he _
      (((barChart red p).system red hs).mem_stabilizer.mp hm)]
  intro he τ ht
  obtain ⟨γ,e⟩ := AutoLift.exists_lift D τ
  apply (algebraMap E D).injective
  rw [← e,he γ (by rw [based_move (barChart red p) red hs e i,ht])]

end
end PhaseTwo.OrbitGroundFace
