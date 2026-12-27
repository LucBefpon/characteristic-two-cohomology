import PhaseTwo.ManuscriptOrbitDoubleCutoff
import PhaseTwo.RepCFaceSplit

/-!
# The order cutoff in every paired orbit closure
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


/-- The assertion immediately after Proposition 9.8. The leading class uses
the group-side height filtration and the order is the actual order at one.
A vector survives exactly on the indicated summands of the face. -/
theorem order_in_height (red : G.Reductive) (d : F.Data) (x : Null G) :
    ∃ (J : Finset F.P) (r : Rows d J (group red x)),
      OppositionStable d J ∧
      FaceConclusion.{0} red d J (lieAct red x) (lieU red x) ∧
      FaceConclusion.{0} red d J (groupAction red x) (groupU red x) ∧
      ∀ (m : ℤ) (q : ℕ) (c : cartanFace d J),
        (∃ (b : Untwist K (groupRing red x)) (hb : b ∈ d.W (group red x).rep m),
          b.val ∈ orderAtOne red x q ∧ r.equiv (d.leading (group red x) m b hb) = c) ↔
        ∀ i : face d J, c.val.coeff i ≠ 0 → d.height i.val = m ∧ q ≤ d.degree i.val := by
  obtain ⟨J,⟨hj,hl,hg,u,v,a,hd⟩,_⟩ := scheme_faces_degree.{0} red d x
  obtain ⟨e,he,_⟩ := unique_restriction red x
  exact ⟨J,a.groupRows,hj,hl,hg,row_cutoff a hd he⟩

end PhaseTwo.ManuscriptOrbit.Double
