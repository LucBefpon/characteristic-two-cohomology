import PhaseTwo.ManuscriptOrbitDoubleFiltration
import PhaseTwo.ManuscriptOrbitDoubleSections

/-!
# The total spaces and all residue field fibers of the paired closures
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

open CharTwo.Extension.TangentAndRees.HeightFiltration

variable {e : lieRing red x ≃ₐ[K] groupRing red x}

abbrev oneRing (red : G.Reductive) (x : Null G) := Family.Rees K (orderAtOne red x)

abbrev twoRing (d : F.Data) (e : lieRing red x ≃ₐ[K] groupRing red x) :=
  (stages red d x).doubleRees (twistEquiv e)

theorem oneParameter (he : RestrictedSplitting red x e)
    (hj : OppositionStable d J) (r : Rows d J (lie red x)) :
    Properties K (oneRing red x) ∧ AllFibers (Polynomial K) (oneRing red x) ∧
    letI := polyMapAlgebra K (lieRing red x)
    Nonempty (Polynomial (lieRing red x) ≃ₐ[Polynomial K] oneRing red x) := by
  let := polyMapAlgebra K (lieRing red x)
  have ht := (total red hj (compare r)).1
  obtain ⟨_,⟨_,hl,_⟩,_⟩ := paired_face.{0} red d x
  let := hl.ring.finite
  have hp : Properties K (Polynomial (lieRing red x)) :=
    ht.of_ring (polyMapRingEquiv (Untwist.of K (lieRing red x)))
  have aux (W : ℕ → Ideal (groupRing red x)) [Symbol.Filtration W]
      (h : (ordinary red x).inducedFilt e = W) :
      Properties K (Family.Rees K W) ∧ AllFibers (Polynomial K) (Family.Rees K W) ∧
      Nonempty (Polynomial (lieRing red x) ≃ₐ[Polynomial K] Family.Rees K W) := by
    subst W
    exact ⟨rees_properties e (ordinary red x) hp,
      (all_polynomial (geometric red x).1).of_equiv ((ordinary red x).constantReesEquiv e).symm,
      ⟨(ordinary red x).constantReesEquiv e⟩⟩
  exact aux _ (original he)

theorem twoParameter (e : lieRing red x ≃ₐ[K] groupRing red x)
    (hj : OppositionStable d J) (r : Rows d J (lie red x)) :
    let H := stages red d x
    letI := H.doubleReesPolyPolyAlgebra (twistEquiv e)
    letI := H.heightReesPolyAlgebra
    letI := polyMapAlgebra (Polynomial K) H.heightRees
    Properties K (twoRing d e) ∧ AllFibers (Polynomial (Polynomial K)) (twoRing d e) ∧
    Module.Free (Polynomial (Polynomial K)) (twoRing d e) ∧
      Nonempty (Polynomial H.heightRees ≃ₐ[Polynomial (Polynomial K)] twoRing d e) := by
  have hp : Properties K (Polynomial (stages red d x).toIncreasing.rees) := by
    rw [stages_eq]
    exact (total red hj (compare r)).2
  have hg : Geometric K (stages red d x).grW := by
    unfold HeightFiltration.grW
    rw [stages_eq]
    exact geometric_graded red d x
  let H := stages red d x
  let := H.doubleReesPolyPolyAlgebra (twistEquiv e)
  let := H.heightReesPolyAlgebra
  let := polyMapAlgebra (Polynomial K) H.heightRees
  exact ⟨double_properties H (twistEquiv e) hp,
    all_double H (twistEquiv e) (geometric red x).2.1 hg,
    H.doubleRees_free (twistEquiv e),⟨H.doubleReesEquiv (twistEquiv e)⟩⟩

def specialization (e : lieRing red x ≃ₐ[K] groupRing red x) (r : Rows d J (lie red x)) :
    let H := stages red d x
    letI := H.doubleReesPolyTAlgebra (twistEquiv e)
    (twoRing d e ⧸ Ideal.span ({H.zDouble (twistEquiv e)} : Set (twoRing d e))) ≃ₐ[Polynomial K]
      shifted d J := by
  have f : (stages red d x).grW ≃ₐ[K] cartanFace d J := by
    unfold HeightFiltration.grW
    rw [stages_eq]
    exact r.equiv
  exact modZ (stages red d x) (twistEquiv e) f (sectionGrade d J)

end PhaseTwo.ManuscriptOrbit.Double
