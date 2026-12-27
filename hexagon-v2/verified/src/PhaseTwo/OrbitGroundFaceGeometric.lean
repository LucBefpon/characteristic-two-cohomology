import PhaseTwo.OrbitFieldTwistGeometric
import PhaseTwo.RepCFacePair
import PhaseTwo.HeightCartan

/-! # Geometric restriction on the actual relative height-graded algebras -/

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


abbrev geoFil := half (height red (onLieRing red x))

theorem cup_preserves : (BarH red).Preserves (geoFil red x) (cupL red x) :=
  preserves red <| equivariant_of_points (G.separating_of_smooth red.smooth)
    (fun g v => (cupL_equiv red x g v).symm)

abbrev cupMap : (BarH red).Gr →ₐ[K] (geoFil red x).Gr := (cup_preserves red x).grMap

def ambient : (BarH red).Gr ≃+* d.GrW (G.cupUntwist red.smooth) :=
  (Untwist.of K _).trans (heightEquiv red d G.cupAction (G.cup_factors red.smooth)).toRingEquiv

def localRing : (geoFil red x).Gr ≃+* d.GrW (firstUntwist (lieAct red x) red.smooth) :=
  (Untwist.of K _).trans (heightEquiv red d (onLieRing red x)
    (factors (OrbitField.geometricCone_factor red x) red.smooth)).toRingEquiv


theorem compare_graded {C : Type} [CommRing C] [Algebra K C]
    {X : G.AlgebraAction B} {Y : G.AlgebraAction C}
    (hX : Representation.FactorsFrobenius X.rep) (hY : Representation.FactorsFrobenius Y.rep)
    {f : B →ₐ[K] C} (hf : (half (height red X)).Preserves (half (height red Y)) f)
    {g : Untwist K B →ₐ[K] Untwist K C}
    (hg : PointEquivariant (X.untwist red.smooth hX) (Y.untwist red.smooth hY) g)
    (hs : ∀ b, g (Untwist.of K _ b) = Untwist.of K _ (f b))
    (a : (half (height red X)).Gr) :
    heightEquiv red d Y hY (Untwist.of K _ (hf.grMap a)) =
      grRes hg (heightEquiv red d X hX (Untwist.of K _ a)) := by
  induction a using (half (height red X)).induction with
  | zero => simp only [map_zero]
  | add a b ha hb => simp only [map_add,ha,hb]
  | hom m z =>
    rw [hf.grMap_term,heightEquiv_term,heightEquiv_term]
    refine Eq.trans ?_ (grRes_leading (d := d) hg m (Untwist.of K _ z.val)
      (convert_mem (height_layers red d X hX) z)).symm
    apply congrArg ((d.heightFiltration (Y.untwist red.smooth hY)).term m)
    exact Subtype.ext (hs z.val).symm

theorem geo_square (a : (BarH red).Gr) :
    localRing red d x (cupMap red x a) =
      grRes (lieU_equiv red x) (ambient red d a) :=
  compare_graded red d (X := G.cupAction) (Y := onLieRing red x) (G.cup_factors red.smooth)
    (factors (OrbitField.geometricCone_factor red x) red.smooth)
    (cup_preserves red x) (lieU_equiv red x) (fun _ => rfl) a

end
end PhaseTwo.OrbitGroundFace
