import PhaseTwo.ManuscriptPicardSectionTranslate

/-!
# The differential of the Laurent family realizes all nontransverse sweep directions
-/

noncomputable section
namespace PhaseTwo.ManuscriptPicard.Unipotent

open Polynomial
open scoped Classical Polynomial TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 260000
set_option synthInstance.maxHeartbeats 35000
namespace SectionOrbit

open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.OrbitRank CharTwo.Lattice
open CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open PhaseTwo.Manuscript.Forms PhaseTwo.Manuscript.ClassFunctions CrossSection

variable {K A R : Type} [Field K] [CommRing A] [Algebra K A]
    [CommRing R] [Algebra K R] {G : AffineGroup K A} {p : ℕ}
    {F : G.Flag} {d : F.Data} {D : System d} {i : Fin F.rank}
    {a b : F.P} {u l : List (Fin F.rank)} {x v : G.lie}
    {z : Fin F.rank → K} {f : G.lie →ₗ[K] K}

open CharTwo.PhaseTwo.AC CharTwo.Extension.FaceData
open CharTwo.Symbol.RationalPath
open PhaseTwo.ManuscriptSpringer

def along [Infinite K] (D : System d) (z : Fin F.rank → K) (x : G.lie) (s : Fin F.rank → K) : G.lie :=
  x - localAd (D.cells z) x + ∑ i, s i • twist D z i

theorem along_velocity [IsAlgClosed K] (r : Rotation D) (z s : Fin F.rank → K)
    {y : K → G.Point K} (hy : HasVelocity y x) :
    HasVelocity (fun t => Point.extend (inputs D (y t) (torusPath s t))
      (r.family (D.cells z)) * (D.cells z)⁻¹) (along D z x s) := by
  have h := (hy.mul (twist_sum D z s)).mul ((inverse hy).conj (D.cells z))
  rw [along,show x - localAd (D.cells z) x + ∑ i, s i • twist D z i =
      x + (∑ i, s i • twist D z i) + localAd (D.cells z) (-x) by rw [map_neg];abel]
  have he (t : K) :
      Point.extend (inputs D (y t) (torusPath s t)) (r.family (D.cells z)) * (D.cells z)⁻¹ =
        y t * ((order F.rank).map (changed D z (torusPath s t))).prod *
          (D.cells z * (y t)⁻¹ * (D.cells z)⁻¹) := by
    rw [Rotation.family,map_mul,map_mul,map_inv,Rotation.first_at,r.second_at,r.cells]
    simp only [mul_assoc]
  simp only [he]
  exact h

theorem Rotation.reached [IsAlgClosed K] [Algebra.FiniteType K A]
    (r : Rotation D) (g : Geometry d) (z : Fin F.rank → K)
    (x : G.lie) (s : Fin F.rank → K) :
    ∃ e : tangentSpace (inputs D 1 1), ∀ a : A, e.val ((r.family (D.cells z)).eval a) =
      (rightTranslate (D.cells z) (along D z x s)).val a := by
  obtain ⟨y,hy⟩ := path g x
  obtain ⟨e,he⟩ := stage_tangent D hy s
  refine ⟨e,fun a => ?_⟩
  have hv := along_velocity r z s hy (G.rightPull (D.cells z) a)
  simp only [right_at,inv_mul_cancel_right,right_counit] at hv
  have hu := he ((r.family (D.cells z)).eval a)
  rw [←Point.extend_eval,r.family_origin] at hu
  exact hu.unique hv

end SectionOrbit

end PhaseTwo.ManuscriptPicard.Unipotent
