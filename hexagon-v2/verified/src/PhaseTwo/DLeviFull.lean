import PhaseTwo.DLeviOrbit
import PhaseTwo.DLeviTransport
import PhaseTwo.DRefineOrbit

/-! # Theorem D on the paired orbits for every presentation of the indicated Levi -/

namespace PhaseTwo.DLevi
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Extension.Rigidity CharTwo.AstraSprint.Levi
open LeviCheck.Position
set_option autoImplicit false
set_option maxHeartbeats 620000
variable {K A B C : Type} [Field K] [CharP K 2] [IsAlgClosed K]
    [CommRing A] [Algebra K A] [Algebra.FiniteType K A] {G : AffineGroup K A}
    [CommRing B] [Algebra K B] [Algebra.FiniteType K B] {L : AffineGroup K B}
    [CommRing C] [Algebra K C] [Algebra.FiniteType K C] {M : AffineGroup K C}
    {F : G.Flag} {J : L.Flag} {P : M.Flag} {d : F.Data} {a : J.Data} {b : P.Data}
    {ι : L.Hom G} {μ : M.Hom G} {e : J.P ≃ₗ[ℤ] F.P} {f : P.P ≃ₗ[ℤ] F.P}
open _root_.PhaseTwo.Rep
variable {w : F.P ≃ₗ[ℤ] F.P}
open CharTwo.Extension.Splitting CharTwo.Extension.Integration
open CharTwo.ExtensionA204.IntegrationDischarge CharTwo.Extension.WeylInvolutions
open CharTwo.Extension.OrbitGeometry CharTwo.AstraSprint.TheoremD CharTwo.AstraSprint.Lines
open CharTwo.AstraSprint.Orbit CharTwo.PhaseTwo.AC
open _root_.PhaseTwo.Orbit _root_.PhaseTwo.Criteria _root_.PhaseTwo.DerivedCover
open _root_.PhaseTwo.DRefine


/-- The flag on the supplied subgroup is entirely arbitrary. Even the
condition of being a Levi follows from the displayed signed-root test. -/
theorem theoremD_orbit (red : G.Reductive) (d : F.Data) (x : Null G) {n : G.Point K}
    (hn : F.Implements n w.toLinearMap) (ho : OpenCell F (expPoint red x).val n)
    (redL : L.Reductive) (h : NegatedRoots d w ι) (a : J.Data) :
    IsLevi ι ∧ List.TFAE [OpenOrbitRational red x, OpenExpIso red x, FixesKernelAt red x,
      TypeAC a ∧ EtaleCover (Commutator.group redL), GoodAt red d (orbitAction red x),
      OrbitAbstract red x, OrbitStable red x, OrbitContract red x,
      EqualSchemeStabilizers red x, StableGood (G.separating_of_smooth red.smooth) d
        (orbitAction red x) (inclusion K (Coord x.property))] := by
  obtain ⟨redH,_,_,⟨_,b,_⟩,t⟩ := DRefine.theoremD_orbit red d x hn ho
  obtain ⟨hi,u,_,_⟩ := presentation red d x hn ho redL h
  rw [criterion redL redH u a b]
  exact ⟨hi,t b⟩

theorem geometric_orbit (red : G.Reductive) (d : F.Data) (x : Null G) {n : G.Point K}
    (hn : F.Implements n w.toLinearMap) (ho : OpenCell F (expPoint red x).val n)
    (redL : L.Reductive) (h : NegatedRoots d w ι) :
    IsLevi ι ∧ (OpenOrbitRational red x ↔ DerivedCover.Geometric redL) := by
  obtain ⟨J⟩ := flag_existence K L redL
  obtain ⟨a⟩ := J.data_exists redL
  obtain ⟨hi,t⟩ := DLevi.theoremD_orbit red d x hn ho redL h a
  exact ⟨hi,(t.out 1 4).trans (geometric_at redL a).symm⟩


end
end PhaseTwo.DLevi
