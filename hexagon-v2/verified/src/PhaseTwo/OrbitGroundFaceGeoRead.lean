import PhaseTwo.OrbitGroundFaceGeoChart
import PhaseTwo.OrbitGroundFaceGeoStrict

/-! # Kernel and polynomial degree detected by the surviving rows -/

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
variable (p : Presentation red.smooth d (barActions red).gr (BarH red).grade (Bdegree red))
    {J : Finset F.P}


abbrev geoDegree (q : ℕ) := symbols (geoFil red x) (Orbit.polynomial red x q)

variable {u : d.UpperIso (G.cupUntwist red.smooth)}
    (t : Rep.PairedFaceActions red x J u (chart red d p))
    (hl : FaceConclusion.{0} red d J (lieAct red x) (lieU red x))

include t hl in
theorem chart_surviving (q : ℕ) (a : (BarH red).Gr) :
    cupMap red x a ∈ geoDegree red x q ↔
      ∀ i : d.Λ, i.val ∈ face d J → d.degree i.val ≠ q →
        (p.equiv (Untwist.of K _ a)).val.coeff i = 0 := by
  have ht := (Rep.lie_face_degree t hl (chart_degree red d p) q
    (localRing red d x (cupMap red x a))).trans
    (CohomologyHeight.geometric_symbols red d (onLieRing red x)
      (factors (OrbitField.geometricCone_factor red x) red.smooth)
      (Orbit.polynomial red x q) (Untwist.of K _ (cupMap red x a)))
  rw [chart_square red d x p t] at ht
  have he : cupMap red x a ∈ geoDegree red x q ↔
      faceDegreePart d J q (faceProj d J t.roots (p.equiv (Untwist.of K _ a))) := ht.symm
  rw [he]
  exact ⟨fun H i hi => H ⟨i.val,hi⟩,fun H i => H (faceToΛ d J i) i.property⟩

variable (hj : OppositionStable d J)
    (hg : FaceConclusion.{0} red d J (groupAction red x) (groupU red x))
include hj hl hg in
theorem geo_read (a : (BarH red).Gr) :
    (cupMap red x a = 0 ↔
      ∀ i : d.Λ, i.val ∈ face d J → (p.equiv (Untwist.of K _ a)).val.coeff i = 0) ∧
    (∀ q : ℕ, cupMap red x a ∈ geoDegree red x q ↔
      ∀ i : d.Λ, i.val ∈ face d J → d.degree i.val ≠ q →
        (p.equiv (Untwist.of K _ a)).val.coeff i = 0) := by
  let w := Classical.choice (CharTwo.theoremB K G red F d).cohomology_weights.upper
  let b : Rep.PairedFaceActions red x J w (chart red d p) :=
    Classical.choice (Rep.paired_face_actions.{0} (d := d) (J := J)
      red x hj hl hg w (chart red d p))
  exact ⟨chart_kernel (J := J) (u := w) red d x p b a,
    fun q => chart_surviving (J := J) (u := w) red d x p b hl q a⟩

end
end PhaseTwo.OrbitGroundFace
