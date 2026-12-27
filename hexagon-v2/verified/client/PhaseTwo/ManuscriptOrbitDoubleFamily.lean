import PhaseTwo.ManuscriptOrbitDoubleRings

/-!
# A Gorenstein total space for the two parameters

The associated graded of the positive height Rees algebra is the section
algebra with one parameter. Adjoining a second one preserves the
symmetric presentation with two successive shifts.
-/

noncomputable section
namespace PhaseTwo.ManuscriptOrbit.Double

open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Vertex CharTwo.Vertex.FRegular CharTwo.FamilyFields
open CharTwo.Extension.TangentAndRees CharTwo.Extension.ConstantRees
open CharTwo.Extension.FaceData CharTwo.Extension.FaceCartan CharTwo.Extension.OrbitGeometry
open CharTwo.AstraSprint.Orbit CharTwo.AstraSprint.Lines
open _root_.PhaseTwo.Orbit _root_.PhaseTwo.Clauses
open scoped Classical TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 180000

variable {K L R S : Type} [Field K] [Field L] [Algebra K L] [CommRing R] [Algebra K R]
    [CommRing S] [Algebra K S]

variable {A : Type} [CommRing A] [Algebra K A] [CharP K 2] [IsAlgClosed K]
    [Algebra.FiniteType K A] {G : AffineGroup K A} {F : G.Flag} {d : F.Data}
    {J : Finset F.P} {red : G.Reductive} {x : Null G}

open _root_.PhaseTwo.Rep

variable {W : Increasing K R}

theorem pairing (red : G.Reductive) (hj : OppositionStable d J) :
    Free.ResiduePairing K (Adjoin.piece (Adjoin.piece (faceDoubleHeightPart d J))) := by
  let := cartanFace_domain d red (J := J)
  have hr : J ⊆ d.roots := hj.1.trans fun _ h => (mem_simpleRoots.mp h).1
  let := cartanFace_finiteType d red hr
  let g := faceHeightGrading d J
  let l := faceDoubleHeightGrading d J
  obtain ⟨m,σ,B,hσ,hB,w,r,u,P,hw⟩ := Free.bounded_presentation g (faceHeight_connected d J red)
    (cartanFace_height_boundedPairing d J red hj)
  let Q := Adjoin.presentation g P
  let T := Adjoin.presentation (Adjoin.grading g) Q
  have hc := Adjoin.connected l (faceDoubleHeight_connected d J red)
  apply T.change_grading (Adjoin.grading (Adjoin.grading g)) (Adjoin.grading (Adjoin.grading l))
    (Adjoin.shifts_symm Q.pos (Adjoin.shifts_symm P.pos hw)) (Adjoin.connected (Adjoin.grading l) hc)
  apply Adjoin.no_constant (Adjoin.grading l) _ Q.pos Q.parameter
  intro q p hq hp
  apply FRegular.polynomial_ext
  intro n
  change (Adjoin.project l 0 p).coeff n = _
  rw [Adjoin.project_coeff,Polynomial.coeff_zero]
  have he : faceDoubleHeightPart d J (2 * (q - n)) (p.coeff n) := fun i hi =>
    hp n i (by change 2 * d.height i.val ≠ 2 * (q - n) at hi; omega)
  by_cases hd : 0 - (n : ℤ) = 2 * (q - n)
  · exact (l.on_pure he _).trans (by
      rw [ite_eq_left hd]
      exact l.positive (by omega) he)
  exact (l.on_pure he _).trans (ite_eq_right hd)

theorem total (red : G.Reductive) (hj : OppositionStable d J)
    (E : Transfer.Height K W (faceHeightPart d J)) :
    Properties K (Polynomial R) ∧ Properties K (Polynomial W.rees) := by
  refine ⟨(filtered red hj E).poly (filtered_poly_gorenstein d J red hj E),
    (rees red hj E).poly ?_⟩
  let := cartanFace_domain d red (J := J)
  have hr : J ⊆ d.roots := hj.1.trans fun _ h => (mem_simpleRoots.mp h).1
  let := cartanFace_finiteType d red hr
  let l := faceDoubleHeightGrading d J
  let H := reesFiltration_comparison E l (fun k x => by
    constructor
    · intro h i hi
      exact h i (by change 2 * d.height i.val ≠ 2 * k; omega)
    · intro h i hi
      exact h i (by change 2 * d.height i.val ≠ 2 * k at hi; omega))
  exact (polyFiltration_comparison H (Adjoin.grading l)).gorenstein_from_residue
    (Adjoin.grading (Adjoin.grading l))
    (Adjoin.connected (Adjoin.grading l) (Adjoin.connected l (faceDoubleHeight_connected d J red)))
    (pairing red hj)

def compare {Y : G.AlgebraAction R} (r : Rows d J Y) :
    Transfer.Height K (d.heightFiltration Y) (faceHeightPart d J) where
  equiv := r.equiv.symm
  bottom := r.bottom
  grade m z := by rw [← r.height,AlgEquiv.apply_symm_apply]

end PhaseTwo.ManuscriptOrbit.Double
