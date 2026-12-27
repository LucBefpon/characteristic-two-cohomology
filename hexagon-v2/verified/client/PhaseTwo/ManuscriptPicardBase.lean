import PhaseTwo.ManuscriptPicardDerived
import PhaseTwo.ManuscriptPicardCanonical
import PhaseTwo.ManuscriptPicardOperator
import PhaseTwo.ManuscriptOrbitSmoothLocal
import PhaseTwo.RepGood

/-!
# The orbit morphism to the normalization downstairs
-/

noncomputable section
namespace PhaseTwo.ManuscriptPicard

open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.AffineGroup.AlgebraAction CharTwo.AstraSprint.Orbit CharTwo.AstraSprint.Lines
open CharTwo.Extension.Integration CharTwo.Extension.OrbitGeometry
open CharTwo.Extension.WeylInvolutions CharTwo.Extension.FaceData CharTwo.Lattice
open _root_.PhaseTwo.Orbit _root_.PhaseTwo.Rep _root_.PhaseTwo.ManuscriptStabilizer
open _root_.PhaseTwo.DerivedCover _root_.PhaseTwo.ManuscriptOrbit.Translation
open scoped Classical TensorProduct
open Algebra.TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 180000

variable {K A B C R S : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    [CommRing C] [Algebra K C] [CommRing R] [Algebra K R] [CommRing S] [Algebra K S]
    {Y : AffineGroup K A} {D : AffineGroup K B} {G : AffineGroup K C}
    {z : Y.Point B} {π : Y.Hom G}
    {F : Y.Flag} {w : F.P ≃ₗ[ℤ] F.P} {n : Y.Point K} {d : F.Data}

open CharTwo.AffineGroup.OrbitRank CharTwo.AffineGroup.Cartier Module
open _root_.PhaseTwo.OrbitFieldGradedLocal _root_.PhaseTwo.DefectGood

variable [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] [Algebra.FiniteType K C]
    {redY : Y.Reductive} {y : Null Y} {red : G.Reductive} {x : Null G}

namespace Label

abbrev morphism (red : G.Reductive) (π : Y.Hom G) (x : Null G) :
    orbit_normal red x →ₐ[K] A := π.pull.comp (orbit_normal red x).val

omit [Algebra.FiniteType K A] in
theorem stable (red : G.Reductive) (π : Y.Hom G) (x : Null G) :
    Stable Y (morphism red π x) := by
  intro g r
  refine ⟨(orbit_normal_action red x).act (π.point g) r,?_⟩
  change π.pull (((orbit_normal_action red x).act (π.point g) r).val) = _
  rw [show ((orbit_normal_action red x).act (π.point g) r).val =
    G.regularL (π.point g) r.val from stationary_act _ _ _ _ _]
  exact (pull_left π g r.val).symm

theorem saturated (m : Mark red redY π x y F w) :
    Saturated (f := morphism red π x) (grading m) := by
  let := redY.domain
  intro a b hb
  change eig m 1 b → eig m 1 (a*b) → eig m 1 a
  rw [eig_one,eig_one,eig_one,← fixed_iff red m.isogeny,← fixed_iff red m.isogeny,
    ← fixed_iff red m.isogeny]
  exact fun h k => fixed_cancel hb h k

omit [Algebra.FiniteType K A] in
theorem smooth (red : G.Reductive) (x : Null G) (u : G.Point K) :
    ringKrullDim (orbit_normal red x) =
      finrank K (tangentSpace (u.eval.comp (orbit_normal red x).val)) := by
  let := orbit_normal_finite red x
  let := (group_normalization red x).target
  let sep := G.separating_of_smooth red.smooth
  apply (ManuscriptOrbit.Smooth.regular_iff _).mp
  apply regular_dense sep (orbit_normal_action red x)
  intro a b he
  apply Subtype.ext
  apply sep
  intro v
  have hl (r : orbit_normal red x) :
      (v*u⁻¹).eval ((orbit_normal_action red x).orbitAt (u.eval.comp (orbit_normal red x).val) r)
        = v.eval r.val := by
    rw [orbitAt_eval]
    change u.eval (((orbit_normal_action red x).act _ r).val) = _
    rw [show ((orbit_normal_action red x).act (v*u⁻¹)⁻¹ r).val =
      G.regularL (v*u⁻¹)⁻¹ r.val from stationary_act _ _ _ _ _]
    rw [← G.regular_apply,G.regular_left,inv_inv,inv_mul_cancel_right,G.regular_apply]
  rw [← hl,← hl,he]

omit [Algebra.FiniteType K A] in
theorem dimension (red : G.Reductive) (π : Y.Hom G) (x : Null G) (g : A →ₐ[K] K) :
    ringKrullDim (orbit_normal red x) =
      finrank K (tangentSpace (g.comp (morphism red π x))) :=
  smooth red x (π.point (⟨g⟩ : Y.Point K))

end Label
end PhaseTwo.ManuscriptPicard
