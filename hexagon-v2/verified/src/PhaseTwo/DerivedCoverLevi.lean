import PhaseTwo.DOrbitGeometry
import PhaseTwo.RepOrbitD
import PhaseTwo.DerivedCoverAbsolute

/-!
# The literal covering condition on the moving Levi for each pair of orbits
-/
namespace PhaseTwo.DerivedCover
noncomputable section
open CharTwo CharTwo.AffineGroup
set_option autoImplicit false
set_option maxHeartbeats 690000

variable {K A I : Type} [Field K] [CommRing A] [Algebra K A]
  {G : AffineGroup K A}

open CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Extension.Splitting CharTwo.Extension.Integration
open CharTwo.ExtensionA204.IntegrationDischarge
open CharTwo.Extension.WeylInvolutions CharTwo.Extension.OrbitGeometry
open CharTwo.AstraSprint.TheoremD CharTwo.AstraSprint.Levi CharTwo.AstraSprint.Lines
open CharTwo.AstraSprint.Orbit CharTwo.PhaseTwo.AC
open _root_.PhaseTwo.Orbit _root_.PhaseTwo.Rep

variable [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] {F : G.Flag}
  {w : F.P ≃ₗ[ℤ] F.P}

/-- Any representative of the open Bruhat cell yields the moving Levi with
the prescribed root system. The covering in the test is a central isogeny
onto that Levi's derived subgroup scheme. -/
theorem at_open_cell (red : G.Reductive) (d : F.Data) (x : Null G) {n : G.Point K}
    (hn : F.Implements n w.toLinearMap) (ho : OpenCell F (expPoint red x).val n) :
    let H := moving_group F n
    ∃ redL : (Hull.scheme H).Reductive, IsLevi (Hull.incl H) ∧ F.T.τ.range ≤ H ∧
      (∃ (FL : (Hull.scheme H).Flag) (dL : FL.Data) (e : FL.P ≃ₗ[ℤ] F.P),
        RootPosition d (Hull.incl H) dL e w) ∧
      (FixesKernelAt red x ↔ CascadeCorootsMod2Indep redL) ∧
      (FixesKernelAt red x ↔ Geometric redL) := by
  obtain ⟨redL,hι,ht,hp,hc,he⟩ := Criteria.at_open_cell red d x hn ho
  exact ⟨redL,hι,ht,hp,hc,he.trans (geometric_iff redL).symm⟩

theorem orbit_iff (red : G.Reductive) (d : F.Data) (x : Null G) {n : G.Point K}
    (hn : F.Implements n w.toLinearMap) (ho : OpenCell F (expPoint red x).val n)
    (redL : (Hull.scheme (moving_group F n)).Reductive) :
    OrbitRational red x ↔ Geometric redL := by
  obtain ⟨_,_,_,_,_,he⟩ := at_open_cell red d x hn ho
  exact (orbit_rational_iff red x).trans he

end
end PhaseTwo.DerivedCover

