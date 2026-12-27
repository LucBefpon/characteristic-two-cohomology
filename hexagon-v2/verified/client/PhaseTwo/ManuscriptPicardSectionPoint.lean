import PhaseTwo.ManuscriptPicardSectionRigid
import PhaseTwo.ManuscriptSubgroups
import PhaseTwo.ManuscriptSteinbergDomain
import PhaseTwo.ManuscriptBoundRoot

/-!
# A section point with dense conjugacy class and full rank of traces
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

variable [IsAlgClosed K] [Algebra.FiniteType K A] [IsDomain A] [Fact p.Prime] [CharP K p]
    [IsDomain (Coord p G)]

theorem regular_value (g : Geometry d) (hr : d.RootRank) (V : Family D) :
    ∃ z : Fin F.rank → K, Power p (D.cells z) ∧ Incidence.Dense p (D.cells z) ∧
      (∀ i, restrict p G (V.χ i) = 0) ∧ Depth.FullRank V.χ (D.cells z).eval := by
  obtain ⟨he,⟨y,hy,hf⟩⟩ := V.point_of_detection p (Density.detects g)
  obtain ⟨z,hz⟩ := V.solvable (0 : Fin F.rank → K)
  have hp : Power p (D.cells z) := by
    apply (trace_equations p G).support
    rw [←he]
    apply Ideal.span_le.mpr
    rintro _ ⟨i,rfl⟩
    rw [SetLike.mem_coe,RingHom.mem_ker,V.formula,hz]
    rfl
  have hχ (i) : restrict p G (V.χ i) = 0 := by
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    rw [← (trace_equations p G).radical,←he]
    exact Ideal.le_radical (Ideal.subset_span (Set.mem_range_self _))
  have hd : Incidence.Dense p (D.cells z) := by
    apply density g hr D z hp
    apply Depth.fibre_bound G (q := restrict p G) (Ideal.Quotient.mkₐ_surjective K _)
      (toPoint hy.on) hχ
    change Depth.FullRank V.χ (point (toPoint hy.on)).eval
    rw [point_toPoint]
    exact hf
  exact ⟨z,hp,hd,hχ,full_dense he hp hd ⟨y,hy,hf⟩⟩

end SectionOrbit

end PhaseTwo.ManuscriptPicard.Unipotent
