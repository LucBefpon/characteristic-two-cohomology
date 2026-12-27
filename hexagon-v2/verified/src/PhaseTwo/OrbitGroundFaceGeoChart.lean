import PhaseTwo.OrbitGroundFaceLift
import PhaseTwo.RepCFaceDegree

/-! # Reading graded restrictions in an arbitrary geometric chart -/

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


def chart : d.HeightIso (G.cupUntwist red.smooth) :=
  liftHeight red d (X := G.cupAction) (G.cup_factors red.smooth) (barActions red).onGr p

theorem chart_value (a : (BarH red).Gr) :
    (chart red d p).equiv (ambient red d a) = p.equiv (Untwist.of K _ a) :=
  congrArg p.equiv ((heightEquiv red d G.cupAction (G.cup_factors red.smooth)).symm_apply_apply _)

theorem chart_degree (q : ℕ) (z : d.GrW (G.cupUntwist red.smooth)) :
    (chart red d p).equiv z ∈ d.cartanPiece d.degree q ↔
      d.inducedPiece (G.cupUntwist red.smooth) (Untwist.sub (G.Hq q)) z := by
  obtain ⟨a,rfl⟩ := (ambient red d).surjective z
  rw [chart_value,p.degree]
  exact (CohomologyHeight.geometric_symbols red d G.cupAction (G.cup_factors red.smooth)
    (G.Hq q) (Untwist.of K _ a)).symm

variable {u : d.UpperIso (G.cupUntwist red.smooth)}
    (t : Rep.PairedFaceActions red x J u (chart red d p))

theorem chart_square (a : (BarH red).Gr) :
    t.lieRows.equiv (localRing red d x (cupMap red x a)) =
      faceProj d J t.roots (p.equiv (Untwist.of K _ a)) := by
  rw [geo_square,← chart_value]
  exact AlgHom.congr_fun t.lie.square (ambient red d a)

include t in
theorem chart_kernel (a : (BarH red).Gr) :
    cupMap red x a = 0 ↔
      ∀ i : d.Λ, i.val ∈ face d J → (p.equiv (Untwist.of K _ a)).val.coeff i = 0 := by
  have h : cupMap red x a = 0 ↔
      p.equiv (Untwist.of K _ a) ∈ RingHom.ker (faceProj d J t.roots) := by
    rw [RingHom.mem_ker,← chart_square red d x p t]
    rw [map_eq_zero_iff t.lieRows.equiv t.lieRows.equiv.injective,
      map_eq_zero_iff (localRing red d x) (localRing red d x).injective]
  rw [h,mem_ker_faceProj]
  exact ⟨fun H i hi => H ⟨i.val,hi⟩,fun H i => H (faceToΛ d J i) i.property⟩

end
end PhaseTwo.OrbitGroundFace
