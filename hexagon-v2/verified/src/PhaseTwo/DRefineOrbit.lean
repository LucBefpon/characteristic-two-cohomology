import PhaseTwo.DRefineFull

/-! # The moving-Levi test on a single flag and the unique normalized Lie orbit action -/

namespace PhaseTwo.DRefine
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.AffineGroup.AlgebraAction
open CharTwo.Extension.Splitting CharTwo.Extension.Integration
open CharTwo.ExtensionA204.IntegrationDischarge CharTwo.ExtensionA204.ChowObstruction
open CharTwo.Extension.WeylInvolutions CharTwo.Extension.OrbitGeometry
open CharTwo.AstraSprint.TheoremD CharTwo.AstraSprint.Levi CharTwo.AstraSprint.Lines
open CharTwo.AstraSprint.Orbit CharTwo.PhaseTwo.AC
open _root_.PhaseTwo.Orbit _root_.PhaseTwo.Rep
open _root_.PhaseTwo.Criteria _root_.PhaseTwo.DerivedCover
set_option autoImplicit false
set_option maxHeartbeats 560000
variable {K A : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] {G : AffineGroup K A}
variable [IsAlgClosed K] {F : G.Flag} {w : F.P ≃ₗ[ℤ] F.P}


/-- For any label of the open B-orbit, restriction to the two represented
orbits, the normalized tests, and the single-point criterion can be
tested on any one datum of the indicated moving Levi. -/
theorem theoremD_orbit (red : G.Reductive) (d : F.Data) (x : Null G) {n : G.Point K}
    (hn : F.Implements n w.toLinearMap) (ho : OpenCell F (expPoint red x).val n) :
    let H := moving_group F n
    ∃ redL : (Hull.scheme H).Reductive, IsLevi (Hull.incl H) ∧ F.T.τ.range ≤ H ∧
      (∃ (FL : (Hull.scheme H).Flag) (dL : FL.Data) (e : FL.P ≃ₗ[ℤ] F.P),
        RootPosition d (Hull.incl H) dL e w) ∧
      ∀ {J : (Hull.scheme H).Flag} (b : J.Data),
        List.TFAE [OpenOrbitRational red x, OpenExpIso red x, FixesKernelAt red x,
          TypeAC b ∧ EtaleCover (Commutator.group redL), GoodAt red d (orbitAction red x),
          OrbitAbstract red x, OrbitStable red x, OrbitContract red x,
          EqualSchemeStabilizers red x, StableGood (G.separating_of_smooth red.smooth) d
            (orbitAction red x) (inclusion K (Coord x.property))] := by
  obtain ⟨redL,hι,ht,hp,Z,hZ,t⟩ := theoremD_scheme_orbit red d x hn ho
  refine ⟨redL,hι,ht,hp,fun b => ?_⟩
  have he : Z = orbitAction red x := (orbit_eq_iff red x).mp (Equivariant.on_act hZ.equivariant)
  subst Z
  rw [← geometric_at redL b,goodAt_iff,stable_good_iff]
  exact t

end
end PhaseTwo.DRefine
