import PhaseTwo.OrbitGroundFaceBar
import PhaseTwo.SplitFieldFixed
import PhaseTwo.OrbitFieldOrder

/-! # Canonical sections over arbitrary fields of characteristic two -/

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


theorem bar_exists : Nonempty (BarRetraction f.cone) := by
  obtain ⟨E,hf,hg,n,b,hb⟩ := UpperField.fixed_chart red
  let := CharP.of_ringHom_of_ne_zero (algebraMap K E) 2 (by decide)
  let D := AlgebraicClosure E
  obtain ⟨y,t⟩ := f.extend E
  let e := hb D
  let r := red.extendField E
  obtain ⟨d⟩ := (e.flag r).data_exists (r.extendField D)
  obtain ⟨p⟩ := GroundSection.presentations r d (e.matches r)
  obtain ⟨P,h,_⟩ := t.face.{0} d
  exact retract_at f t d (e.matches r) p h

/-- The unique height-preserving rational section, automatically multiplicative. -/
def barRetraction : BarRetraction c := Classical.choice (bar_exists c.pair)

end
end PhaseTwo.OrbitGroundFace
