import PhaseTwo.ManuscriptVolumeRootScale

/-!
# Scaling and the normalized orbit algebra
-/
namespace PhaseTwo.ManuscriptVolume
noncomputable section
open CharTwo CharTwo.Lattice CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.AffineGroup.AlgebraAction CharTwo.AffineGroup.Cartier
open CharTwo.AstraSprint.Orbit CharTwo.AstraSprint.Lines CharTwo.AstraSprint.TheoremD CharTwo.AstraSprint.Levi
open CharTwo.Extension.Integration CharTwo.Extension.OrbitGeometry CharTwo.Extension.Splitting
open CharTwo.ExtensionA204.OrbitAndOrdinary CharTwo.Extension.WeylInvolutions CharTwo.Extension.FaceData
open _root_.PhaseTwo.Rep _root_.PhaseTwo.Orbit _root_.PhaseTwo.DefectGood
open scoped Classical TensorProduct Matrix
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 190000

variable {K A B : Type} [Field K] [IsAlgClosed K] [CommRing A] [Algebra K A]
    [CommRing B] [Algebra K B] {G : AffineGroup K A} {F : G.Flag} {d : F.Data}
    {w : F.P ≃ₗ[ℤ] F.P} {n : G.Point K} {a b : F.P} {J P : Finset F.P}
    {L : AffineGroup K B} {FL : L.Flag} {dL : FL.Data} {ι : L.Hom G}
    {e : FL.P ≃ₗ[ℤ] F.P}

open _root_.PhaseTwo.OrbitFieldStabilizer CharTwo.ExtensionA204.FaceAndDoubleRees
open Module CharTwo.Symbol
variable [CharP K 2] [Algebra.FiniteType K A]
    {red : G.Reductive} {y : Null G} {u : G.Point K} {c : Kˣ}

abbrev inj (red : G.Reductive) (y : Null G) : Coord y.property →ₐ[K] S red y :=
  DefectGood.inclusion (lieAct red y) (atRep y.property) red.smooth

theorem normal (red : G.Reductive) (y : Null G) :
    Normalizes (lieAct red y)
      (modelAction (lieAct red y) (atRep y.property) red.smooth) (inj red y) := by
  let := Multiplicity.lie_finite red y
  exact chain_normalizes red (restriction_and_images red y).2.2.1

theorem regular_square (red : G.Reductive) (y : Null G) (a : S red y) :
    ∃ b : G.Cone, regular red y b = a^2 := by
  obtain ⟨b,hb⟩ := (normal red y).squares a
  obtain ⟨q,rfl⟩ := quotient_surjective y.property b
  exact ⟨q,hb⟩

theorem scale_regular (red : G.Reductive) (y : Null G) (c : Kˣ) (b : G.Cone) :
    scale red y c (regular red y b) = regular red y (coneDilation G c b) :=
  Subtype.ext (regular_pull red (scalable red y.property c).choose_spec b)

theorem scale_right (red : G.Reductive) (hu : localAd u y.val = (c:K) • y.val) (a : S red y) :
    (scale red y c a).val = G.rightPull u a.val := by
  let := red.domain
  let := G.coordinate_char
  obtain ⟨b,hb⟩ := regular_square red y a
  apply frobenius_inj A 2
  rw [frobenius_def,frobenius_def,← map_pow]
  change ((scale red y c a)^2).val = G.rightPull u (a^2).val
  rw [← map_pow,← hb,scale_regular,regular_pull red hu]

theorem scale_one (red : G.Reductive) (y : Null G) (a : S red y) : scale red y 1 a = a := by
  let := (normal red y).target
  let := CharP.of_ringHom_of_ne_zero (algebraMap K (S red y)) 2 (by decide)
  obtain ⟨b,hb⟩ := regular_square red y a
  apply frobenius_inj (S red y) 2
  rw [frobenius_def,frobenius_def,← map_pow,← hb,scale_regular,coneDilation_one]

theorem scale_mul (red : G.Reductive) (y : Null G) (a : S red y) (c t : Kˣ) :
    scale red y c (scale red y t a) = scale red y (c*t) a := by
  let := (normal red y).target
  let := CharP.of_ringHom_of_ne_zero (algebraMap K (S red y)) 2 (by decide)
  obtain ⟨b,hb⟩ := regular_square red y a
  apply frobenius_inj (S red y) 2
  rw [frobenius_def,frobenius_def,← map_pow,← map_pow,← map_pow,← hb,
    scale_regular,scale_regular,scale_regular,coneDilation_mul]

end
end PhaseTwo.ManuscriptVolume
