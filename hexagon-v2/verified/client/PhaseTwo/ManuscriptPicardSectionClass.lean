import PhaseTwo.ManuscriptPicardSectionDense
import PhaseTwo.ManuscriptSteinbergFundamental

/-!
# Dense regular unipotent class from the root geometry

The trace equations give an upper bound for the dimension of the
unipotent locus. The ordered product gives the matching lower bound
for the dimension of its own orbit.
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

variable [IsAlgClosed K] [Algebra.FiniteType K A] [IsDomain A] [Fact p.Prime] [CharP K p]
    [IsDomain (Coord p G)]

theorem dense_class_of_family (g : Geometry d) (hr : d.RootRank) (V : Family D) :
    DenseClass p G K := by
  have he := V.trace_span (Density.detects g)
  obtain ⟨z,hz⟩ := V.solvable (0 : Fin F.rank → K)
  have hp : Power p (D.cells z) := by
    apply (trace_equations p G).support
    rw [←he]
    apply Ideal.span_le.mpr
    rintro _ ⟨i,rfl⟩
    rw [SetLike.mem_coe,RingHom.mem_ker,V.formula,hz]
    rfl
  refine ⟨_,hp,density g hr D z hp ?_⟩
  obtain ⟨y,hy,hf⟩ := V.point_of_span p he
  have hχ (i) : restrict p G (V.χ i) = 0 := by
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    rw [← (trace_equations p G).radical,←he]
    exact Ideal.le_radical (Ideal.subset_span (Set.mem_range_self _))
  apply Depth.fibre_bound G (q := restrict p G) (Ideal.Quotient.mkₐ_surjective K _)
    (toPoint hy.on) hχ
  change Depth.FullRank V.χ (point (toPoint hy.on)).eval
  rw [point_toPoint]
  exact hf

theorem dense_class [IsIntegrallyClosed A] (g : Geometry d) (hr : d.RootRank)
    (hc : Function.Bijective (restriction d)) : DenseClass p G K := by
  obtain ⟨D,hD⟩ := based g hc
  obtain ⟨V⟩ := family g D hD
  exact dense_class_of_family g hr V

end SectionOrbit

end PhaseTwo.ManuscriptPicard.Unipotent
