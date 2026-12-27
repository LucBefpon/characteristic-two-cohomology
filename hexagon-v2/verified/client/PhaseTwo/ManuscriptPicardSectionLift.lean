import PhaseTwo.ManuscriptPicardSectionKernel
import PhaseTwo.ChartDual
import PhaseTwo.ManuscriptSpringerOpen

/-!
# Surjectivity on dual-number points of the regular unipotent fibre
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

open CharTwo.Symbol.Jets PhaseTwo.Chart

variable [IsAlgClosed K] [Algebra.FiniteType K A] {χ : Fin F.rank → A}

theorem Rotation.lift (r : Rotation D) (g : Geometry d) (hr : d.RootRank)
    (hw : Power p (D.cells z)) (he : ∀ i, restrict p G (χ i) = 0)
    (hf : Depth.FullRank χ (D.cells z).eval)
    (l : Coord p G →ₐ[K] Trunc K 2)
    (hl : (DualTest.origin K K).comp l = (inputs D 1 1).comp (toPoint (r.on g hw))) :
    ∃ y : Stage D →ₐ[K] Trunc K 2, (DualTest.origin K K).comp y = inputs D 1 1 ∧
      y.comp (toPoint (r.on g hw)) = l := by
  have h : (res K).comp (l.comp (restrict p G)) = (D.cells z).eval := by
    have hh := congrArg point hl
    rw [point_comp,point_comp,point_toPoint,r.family_origin] at hh
    exact congrArg Point.eval hh
  obtain ⟨v,hv⟩ := tangent_of_germ h
  have hv₀ (i) : v.val (χ i) = 0 := by
    rw [←germ_vel,hv,AlgHom.comp_apply,he,map_zero,map_zero]
  obtain ⟨x,s,rfl⟩ := kernel (D := D) (z := z) g hr hf (r.along_zero g hw he) hv₀
  obtain ⟨e,he'⟩ := r.reached g z x s
  refine ⟨germ e,germ_res _,AlgHom.ext fun b => ?_⟩
  obtain ⟨a,rfl⟩ := Ideal.Quotient.mkₐ_surjective K (ideal p G) b
  rw [AlgHom.comp_apply,toPoint_eval]
  exact (congrArg₂ term (congrArg (fun w : G.Point K => w.eval a) (r.family_origin (D.cells z))) (he' a)).trans
    (DFunLike.congr_fun hv a)

end SectionOrbit

end PhaseTwo.ManuscriptPicard.Unipotent
