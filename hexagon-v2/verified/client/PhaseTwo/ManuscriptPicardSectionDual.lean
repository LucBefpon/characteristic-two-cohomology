import PhaseTwo.ManuscriptPicardSectionMark
import PhaseTwo.ManuscriptSubgroupsTangent

/-!
# Compatibility of the standard flag with dual-number points

Compatible ordinary points force the marked flag into the Borel.
The smooth tangent calculation and lifting to every jet order carry
each equation of that Borel to compatible dual-number points.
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

open CharTwo.Symbol.Jets
variable {C : Type} [CommRing C] [Algebra K C] {N : AffineGroup K C} {j : N.Hom G}
    {k w : G.Point K}

open PhaseTwo.ManuscriptSubgroups

variable [IsAlgClosed K] [Algebra.FiniteType K A] [Fact p.Prime] [CharP K p]
    {χ : Fin F.rank → A}

theorem Rotation.marked_dual (r : Rotation D) (g : Geometry d) (hr : d.RootRank)
    (hw : Power p (D.cells z)) (he : ∀ i, restrict p G (χ i) = 0)
    (hf : Depth.FullRank χ (D.cells z).eval) (hj : Upper p j)
    (hs : Incidence.Standard j (Hull.incl (F.T.half d.twiceRho)) (k*D.cells z*k⁻¹))
    (l : Stage D →ₐ[K] Trunc K 2) (e : C →ₐ[K] Trunc K 2)
    (hl : (DualTest.origin K K).comp l = inputs D 1 1)
    (hh : Point.extend l (r.family (D.cells z)) = Point.extend e (radicalPoint j k)) :
    Point.extend l (r.mark k) ∈ ((Hull.incl (F.T.half d.twiceRho)).point (R := Trunc K 2)).range := by
  let := hj.closed.finite_type
  let := finite_stage D
  let f : Coord p G →ₐ[K] Stage D := toPoint (r.on g hw)
  let i : Coord p G →ₐ[K] C := toPoint (radical_on hj k)
  have hm {T : Type} [CommRing T] [Algebra K T] (a : Stage D →ₐ[K] T) (b : C →ₐ[K] T) :
      a.comp f = b.comp i ↔ Point.extend a (r.family (D.cells z)) =
        Point.extend b (radicalPoint j k) := by
    rw [←point_injective.eq_iff,point_comp,point_comp,show f = _ from rfl,
      show i = _ from rfl,point_toPoint,point_toPoint]
  apply (Hull.points _ _).mpr
  intro a ha
  refine ManuscriptSubgroups.tangent f i (inputs D 1 1) ((DualTest.origin K K).comp e)
    (SmoothAt.of_smooth _ (G := prodGroup G (splitTorus K F.rank)) (smooth_stage g))
    (SmoothAt.of_smooth _ (G := N) hj.space.smooth)
    (r.lift g hr hw he hf) (r := (r.mark k).eval a) ?_ l e hl rfl ((hm l e).mpr hh)
  intro a' b' hh'
  exact ha _ (r.marked hs a' b' ((hm a' b').mp hh'))

end SectionOrbit

end PhaseTwo.ManuscriptPicard.Unipotent
