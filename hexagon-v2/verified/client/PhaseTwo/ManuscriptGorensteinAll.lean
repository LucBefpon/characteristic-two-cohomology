import PhaseTwo.ManuscriptGorenstein

/-!
# The complete group-side Corollary 10.2
-/
namespace PhaseTwo.ManuscriptGorenstein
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
open _root_.PhaseTwo.Manuscript.Cartan CharTwo.AstraSprint CharTwo.AstraSprint.FaceRegular
open _root_.PhaseTwo.DerivedCover CharTwo.PhaseTwo.AC
open _root_.PhaseTwo.ManuscriptIdeal

open LeviCheck
universe u

theorem corollary10_2 (red : G.Reductive) (d : F.Data) :
    IsIntegrallyClosed G.Involutions ∧ ∀ x : Null G,
      Gorenstein (orbit_normal red x) ∧
      (∃ (n : G.Point K) (w : F.P ≃ₗ[ℤ] F.P),
        F.Implements n w.toLinearMap ∧ OpenCell F (expPoint red x).val n) ∧
      ∀ {n : G.Point K} {w : F.P ≃ₗ[ℤ] F.P},
        F.Implements n w.toLinearMap → OpenCell F (expPoint red x).val n →
        Ordinary.{u} red.smooth d w (groupAction red x) (orbit_normal_action red x)
          (group_inclusion red x) ∧
        ((∃ I : GoodFiltrationSub d (G.involutionAction red.smooth).rep
            ((groupIdeal red x).restrictScalars K),
            StrictStages ((groupIdeal red x).restrictScalars K) I.stage ∧
              RationalSub I (G.separating_of_smooth red.smooth)) ↔ Included d w) ∧
        (Included d w → IsIntegrallyClosed (GroupCoord red x)) := by
  refine ⟨involutions red,fun x => ⟨normalizations red x,?_,fun hn ho =>
    ⟨group_ordinary red d x hn ho,criterion red d x hn ho⟩⟩⟩
  obtain ⟨g,hg,w,hw,_⟩ := exists_open_pair red d x
  refine ⟨_,w,hw,1,F.plus.one_mem,1,F.plus.one_mem,?_⟩
  rw [one_mul,mul_one]
  exact ⟨isConj_iff.mpr ⟨g,(expPoint_equivariant red g x).symm⟩,hg⟩

end
end PhaseTwo.ManuscriptGorenstein
