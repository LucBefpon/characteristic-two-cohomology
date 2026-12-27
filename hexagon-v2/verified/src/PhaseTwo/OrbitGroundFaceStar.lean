import PhaseTwo.OrbitGroundFaceOnFace
import PhaseTwo.CartanStarOrbit
import PhaseTwo.AutoLift

/-! # The geometric star action fixes the face of a ground orbit form -/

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


include f h hs in
theorem face_based_of_lift {τ : E ≃ₐ[K] E} {γ : D ≃ₐ[K] D}
    (e : ∀ z : E, γ (algebraMap E D z) = algebraMap E D (τ z)) (a : F.P) :
    based red F γ a ∈ face d P ↔ a ∈ face d P := by
  by_cases ha : a ∈ d.Λ
  · obtain ⟨p⟩ := GroundSection.presentations (red.extendField E) d hs
    have hq := based_move (barChart red p) red hs e ⟨a,ha⟩
    change based red F γ a = _ at hq
    rw [hq]
    exact coneLabels_move f t d hs p h τ ⟨a,ha⟩
  exact iff_of_false (fun k => ha ((based_lambda red d γ a).mp k.1)) (fun k => ha k.1)

variable [Normal K E]

include f h hs in
theorem face_based (γ : D ≃ₐ[K] D) (a : F.P) :
    based red F γ a ∈ face d P ↔ a ∈ face d P :=
  face_based_of_lift f t d hs h (τ := γ.restrictNormal E)
    (fun z => (γ.restrictNormal_commutes E z).symm) a

variable [FiniteDimensional K E]

theorem absolute_orbit (i j : d.Λ) :
    j ∈ ((barChart red p).system red hs).orbit i ↔ ∃ γ : D ≃ₐ[K] D, based red F γ i.val = j.val := by
  rw [GaloisBlock.System.mem_orbit]
  constructor
  · rintro ⟨τ,rfl⟩
    obtain ⟨γ,e⟩ := AutoLift.exists_lift D τ
    exact ⟨γ,based_move (barChart red p) red hs e i⟩
  rintro ⟨γ,e⟩
  exact ⟨γ.restrictNormal E,Subtype.ext
    ((based_restrict (barChart red p) red hs γ i).symm.trans e)⟩

end
end PhaseTwo.OrbitGroundFace
