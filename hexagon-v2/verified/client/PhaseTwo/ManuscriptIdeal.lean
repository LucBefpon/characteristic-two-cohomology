import PhaseTwo.ManuscriptIdealNecessary

/-!
# The ideal criterion and normality statement of Corollary 10.2
-/
namespace PhaseTwo.ManuscriptIdeal
noncomputable section
open CharTwo CharTwo.Symbol CharTwo.Lattice CharTwo.AffineGroup CharTwo.AffineGroup.Flag
open CharTwo.AffineGroup.Flag.Data CharTwo.AffineGroup.AlgebraAction
open CharTwo.AstraSprint.Orbit CharTwo.AstraSprint.Lines CharTwo.AstraSprint.TheoremD
open CharTwo.Extension.Integration CharTwo.Extension.OrbitGeometry
open CharTwo.ExtensionA204.OrbitAndOrdinary CharTwo.Extension.WeylInvolutions
open _root_.PhaseTwo.Rep _root_.PhaseTwo.Orbit _root_.PhaseTwo.ManuscriptOrdinary
open _root_.PhaseTwo.ManuscriptNormal
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 820000
set_option synthInstance.maxHeartbeats 160000

variable {K A B C : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    [CommRing C] [Algebra K C] {G : AffineGroup K A} {F : G.Flag} {d : F.Data}
    {X : G.AlgebraAction B} {Y : G.AlgebraAction C} {i : B →ₐ[K] C}
    {w : F.P ≃ₗ[ℤ] F.P} {n : G.Point K} {a b : F.P}
open CharTwo.Extension.TangentAndRees CharTwo.Extension.FaceData
open CharTwo.Extension.Splitting CharTwo.ExtensionA204.IntegrationDischarge
variable [IsAlgClosed K] [CharP K 2] [Algebra.FiniteType K A]

open PhaseTwo.Manuscript LeviCheck

theorem criterion (red : G.Reductive) (d : F.Data) (x : Null G)
    (hn : F.Implements n w.toLinearMap) (ho : OpenCell F (expPoint red x).val n) :
    ((∃ I : GoodFiltrationSub d (G.involutionAction red.smooth).rep
        ((groupIdeal red x).restrictScalars K),
        StrictStages ((groupIdeal red x).restrictScalars K) I.stage ∧ RationalSub I (G.separating_of_smooth red.smooth)) ↔
      Included d w) ∧
    (Included d w → IsIntegrallyClosed (GroupCoord red x)) := by
  rw [← is_ideal]
  refine ⟨⟨?_,?_⟩,fun h => (sufficient red x hn ho h).2⟩
  · rintro ⟨I,_⟩
    exact necessary red x hn ho I
  · intro h
    obtain ⟨J⟩ := (sufficient red x hn ho h).1
    obtain ⟨I,hs,_⟩ := strict_sub red J
    exact ⟨I,hs,rational_sub I _⟩

end
end PhaseTwo.ManuscriptIdeal
