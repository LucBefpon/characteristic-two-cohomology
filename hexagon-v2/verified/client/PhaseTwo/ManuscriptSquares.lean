import PhaseTwo.ManuscriptNormalDerived
import PhaseTwo.ACCriterion
import PhaseTwo.DefectGood

/-!
# The three square and index conditions in Corollary 10.5

The Tate square test is intrinsic, so the vanishing of the defect for
one flag implies its vanishing for every flag. Theorem D then transfers
normality from the involution variety to the cone.
-/
namespace PhaseTwo.ManuscriptSquares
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

open CharTwo.PhaseTwo.AC

def Group (red : G.Reductive) : Prop :=
  (↑(OrbitRow.middle red.tateEvaluation.toAlgHom).range : Set G.Involutions) =
    {b | ∃ a : G.Involutions, a^2 = b}

def Lie (red : G.Reductive) : Prop :=
  (↑(OrbitRow.middle red.extEvaluation.toAlgHom).range : Set G.Cone) =
    {b | ∃ a : G.Cone, a^2 = b}

theorem criteria (red : G.Reductive) (d : F.Data) :
    (Group red ↔ d.f = 0) ∧ (Lie red ↔ d.f = 0 ∧ IsIntegrallyClosed G.Cone) := by
  obtain ⟨r⟩ := d.cascadeParameters_exist red
  obtain ⟨_,_,_,_,hg,hl⟩ := (d.degrees red).both r (r.negative red)
  constructor
  · rw [Group,hg.locus,hg.smooth]
    exact and_iff_left (involutions red)
  rw [Lie,hl.locus,hl.smooth]

theorem independent (red : G.Reductive) (hf : d.f = 0) :
    CascadeCorootsMod2Indep red := by
  intro F' e
  have he := (criteria red e).1.mp ((criteria red d).1.mpr hf)
  exact (defect_zero_rootType red he).coroot_indep

theorem square_index (red : G.Reductive) (d : F.Data) :
    (Lie red ↔ d.f = 0) ∧ (Group red ↔ d.f = 0) ∧
      (d.f = 0 → IsIntegrallyClosed G.Cone ∧ ExpIsVarietyIso red) := by
  have hi (hf : d.f = 0) : IsIntegrallyClosed G.Cone ∧ ExpIsVarietyIso red := by
    have h := iso_of_independent red (independent red hf)
    refine ⟨?_,h⟩
    obtain ⟨e,_⟩ := h
    let := involutions red
    exact IsIntegrallyClosed.of_equiv e.toRingEquiv
  exact ⟨(criteria red d).2.trans ⟨And.left,fun h => ⟨h,(hi h).1⟩⟩,(criteria red d).1,hi⟩

end
end PhaseTwo.ManuscriptSquares
