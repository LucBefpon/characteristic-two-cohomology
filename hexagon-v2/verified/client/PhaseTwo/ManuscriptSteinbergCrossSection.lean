import PhaseTwo.ManuscriptSteinbergSolve

/-! # The ordered Steinberg product gives a polynomial section for the fundamental characters -/

namespace PhaseTwo.ManuscriptPicard.Unipotent.CrossSection
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.OrbitRank CharTwo.Lattice
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 80000

variable {K A B R M ι : Type} [Field K] [CommRing A] [Algebra K A]
  [CommRing B] [Algebra K B] [CommRing R] [Algebra K R]
  [AddCommGroup M] [Module K M] {G : AffineGroup K A} {r p : ℕ}

open CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open PhaseTwo.Manuscript.Forms PhaseTwo.Manuscript.ClassFunctions
variable {F : G.Flag} {d : F.Data}

variable [Infinite K]

namespace System
variable (D : System d)

/-- Root elements and their reflection representatives over a test algebra. -/
def liftFactor (i : Fin F.rank) (z : R) : G.Point R :=
  Point.extend (Polynomial.aeval z) (D.pin i).plus.path *
    Point.extend (Algebra.ofId K R) (D.pin i).n

theorem liftFactor_apply (f : R →ₐ[K] K) (i : Fin F.rank) (z : R) :
    Point.extend f (D.liftFactor i z) = D.factor i (f z) := by
  have hp : Point.extend f (Point.extend (Polynomial.aeval z) (D.pin i).plus.path) =
      (D.pin i).plus.u (f z) := by
    rw [← (D.pin i).plus.path_at (f z)]
    apply Point.ext
    apply AlgHom.ext
    intro a
    rw [Point.specializeAt_eval,Point.extend_eval,Point.extend_eval,
      ← Polynomial.aeval_algHom_apply,Polynomial.coe_aeval_eq_eval]
  have hn : Point.extend f (Point.extend (Algebra.ofId K R) (D.pin i).n) = (D.pin i).n := by
    apply Point.ext
    apply AlgHom.ext
    intro a
    rw [Point.extend_eval,Point.extend_eval]
    exact f.commutes _
  rw [liftFactor,map_mul,hp,hn]
  rfl

def liftCells (z : Fin F.rank → R) : G.Point R :=
  ((List.finRange F.rank).map (fun i => D.liftFactor i (z i))).prod

theorem liftCells_apply (f : R →ₐ[K] K) (z : Fin F.rank → R) :
    Point.extend f (D.liftCells z) = D.cells (f ∘ z) := by
  rw [liftCells,map_list_prod,List.map_map,cells,word]
  simp only [Function.comp_def,D.liftFactor_apply]

end System

namespace Family
variable {D : System d} (V : Family D)

theorem section_exists : Section K V.χ := by
  obtain ⟨y,hy⟩ := V.solvable (MvPolynomial.X : Fin F.rank → MvPolynomial (Fin F.rank) K)
  refine ⟨(D.liftCells y).eval,fun i => sub_eq_zero.mp ?_⟩
  apply Lattice.polynomial_zero
  intro z
  let f : MvPolynomial (Fin F.rank) K →ₐ[K] K := MvPolynomial.aeval z
  rw [map_sub,sub_eq_zero,← Point.extend_eval,D.liftCells_apply,V.formula]
  have he := congrArg f (hy i)
  rw [map_add,V.rest_map] at he
  exact he

theorem point_of_span [Algebra.FiniteType K A] (p : ℕ) [Fact p.Prime] [CharP K p]
    (he : Ideal.span (Set.range V.χ) = traceIdeal G) :
    ∃ x : G.Point K, Power p x ∧ Depth.FullRank V.χ x.eval :=
  point p he V.section_exists

end Family

end
end PhaseTwo.ManuscriptPicard.Unipotent.CrossSection
