import PhaseTwo.OrbitGroundFaceGeometric

/-! # Deriving a geometric height presentation from any rational Cartan presentation -/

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
variable [IsAlgClosed K] {F : G.Flag} (red : G.Reductive) (d : F.Data) (x : Null G)


def liftHeight {X : G.AlgebraAction B}
    (hX : Representation.FactorsFrobenius X.rep)
    {Y : G.AlgebraAction (half (height red X)).Gr}
    (hY : (half (height red X)).Induced X Y)
    {D : ℕ → Submodule K (half (height red X)).Gr}
    (p : Presentation red.smooth d Y (half (height red X)).grade D) :
    d.HeightIso (X.untwist red.smooth hX) where
  equiv := (heightEquiv red d X hX).symm.trans p.equiv
  height m z := by
    let e := heightEquiv red d X hX
    obtain ⟨a,rfl⟩ := e.surjective z
    change p.equiv (e.symm (e a)) ∈ _ ↔ _
    rw [e.symm_apply_apply,p.row]
    exact (heightEquiv_grade red d X hX m a).symm
  action m b hb g i y := by
    let W := X.untwist red.smooth hX
    obtain ⟨U,hU⟩ := Rep.rational_height_exists (G.separating_of_smooth red.smooth) d W
    let e := heightEquiv red d X hX
    have he : RationalIso (Y.untwist red.smooth p.factor) U e :=
      heightEquiv_rational red d X hX p.factor hY hU.induced
    have hs : RationalIso U (Y.untwist red.smooth p.factor) e.symm :=
      ⟨he.backward,he.forward⟩
    let R := e.symm.trans p.equiv
    have ht : RationalIso U p.action R := CohomologyHeight.trans hs p.rational
    let z := d.leading W m b hb
    have ha : U.act g z = d.leading W m (W.act g b) (d.W_act W hb g) :=
      Rep.height_act hU g m ⟨b,hb⟩
    change (R (d.leading W m (W.act g b) _)).val.coeff i y = (R z).val.coeff i (g⁻¹*y)
    rw [← ha,← show p.action.act g (R z) = R (U.act g z) from Equivariant.on_act ht.forward g z,p.translation]

end
end PhaseTwo.OrbitGroundFace
