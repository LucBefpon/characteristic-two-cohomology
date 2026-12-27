import PhaseTwo.ManuscriptOrbitDoubleAction
import PhaseTwo.ManuscriptOrbitDoubleTotals
import PhaseTwo.RepCFaceDegree

/-!
# Proposition 9.8 for the two closures of each orbit pair

The first variable of the iterated polynomial ring is height z, the
second is t. The coefficient action and `intrinsic` identify the
outer filtration with height on the untwisted order family.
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
set_option maxHeartbeats 2800000
set_option synthInstance.maxHeartbeats 180000

variable {K L R S : Type} [Field K] [Field L] [Algebra K L] [CommRing R] [Algebra K R]
    [CommRing S] [Algebra K S]

variable {A : Type} [CommRing A] [Algebra K A] [CharP K 2] [IsAlgClosed K]
    [Algebra.FiniteType K A] {G : AffineGroup K A} {F : G.Flag} {d : F.Data}
    {J : Finset F.P} {red : G.Reductive} {x : Null G}

open _root_.PhaseTwo.Rep
open CharTwo.Extension.TangentAndRees.HeightFiltration

def First (red : G.Reductive) (x : Null G) : Prop :=
  Properties K (oneRing red x) ∧ AllFibers (Polynomial K) (oneRing red x) ∧
    letI := polyMapAlgebra K (lieRing red x)
    Nonempty (Polynomial (lieRing red x) ≃ₐ[Polynomial K] oneRing red x)

def Second (d : F.Data) (e : lieRing red x ≃ₐ[K] groupRing red x) : Prop :=
  let H := stages red d x
  letI := H.doubleReesPolyPolyAlgebra (twistEquiv e)
  letI := H.heightReesPolyAlgebra
  letI := polyMapAlgebra (Polynomial K) H.heightRees
  Properties K (twoRing d e) ∧ AllFibers (Polynomial (Polynomial K)) (twoRing d e) ∧
  Module.Free (Polynomial (Polynomial K)) (twoRing d e) ∧
  Nonempty (Polynomial H.heightRees ≃ₐ[Polynomial (Polynomial K)] twoRing d e)

def Special (d : F.Data) (J : Finset F.P) (e : lieRing red x ≃ₐ[K] groupRing red x) : Prop :=
  let H := stages red d x
  letI := H.doubleReesPolyTAlgebra (twistEquiv e)
  Nonempty ((twoRing d e ⧸ Ideal.span ({H.zDouble (twistEquiv e)} : Set (twoRing d e)))
      ≃ₐ[Polynomial K] shifted d J)

def Parameters (d : F.Data) {e : lieRing red x ≃ₐ[K] groupRing red x}
    (he : RestrictedSplitting red x e) : Prop :=
  (∃ f : family e ≃ₐ[K] Untwist K (oneRing red x),
    f (Family.t K ((internal red x).inducedFilt (twistEquiv e))) =
      Untwist.of K _ (Family.t K (orderAtOne red x))) ∧
  (∀ m : ℕ, (stages red d x).reesHeight (twistEquiv e) m = d.W (action he).rep m)

theorem parameters (d : F.Data) {e : lieRing red x ≃ₐ[K] groupRing red x}
    (he : RestrictedSplitting red x e) : Parameters d he := by
  exact ⟨⟨untwistRees (inverse_order he),untwist_t (inverse_order he)⟩,intrinsic he d⟩

theorem proposition9_8 (red : G.Reductive) (d : F.Data) (x : Null G) :
    ∃ (e : lieRing red x ≃ₐ[K] groupRing red x) (he : RestrictedSplitting red x e)
      (J : Finset F.P) (r : Rows d J (lie red x)),
      OppositionStable d J ∧
      FaceConclusion.{0} red d J (lieAct red x) (lieU red x) ∧
      FaceConclusion.{0} red d J (groupAction red x) (groupU red x) ∧
      (∀ (q : ℕ) (z : d.GrW (lie red x)),
        faceDegreePart d J q (r.equiv z) ↔
          d.inducedPiece (lie red x) (Untwist.sub (polynomial red x q)) z) ∧
      Parameters d he ∧ First red x ∧ Second d e ∧ Special d J e := by
  obtain ⟨J,⟨hj,hl,hg,u,v,a,hd⟩,_⟩ := scheme_faces_degree.{0} red d x
  obtain ⟨e,he,_⟩ := unique_restriction red x
  refine ⟨e,he,J,a.lieRows,hj,hl,hg,hd,parameters d he,?_,?_,?_⟩
  · exact oneParameter he hj a.lieRows
  · exact twoParameter e hj a.lieRows
  · exact ⟨specialization e a.lieRows⟩

end PhaseTwo.ManuscriptOrbit.Double
