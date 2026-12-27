import PhaseTwo.DLeviFull

/-! # Existence and uniqueness of the label, the Levi, and every orbit test -/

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


theorem all_orbits (red : G.Reductive) (d : F.Data) (x : Null G) :
    ∃! v : F.P ≃ₗ[ℤ] F.P, ∃ n : G.Point K,
      F.Implements n v.toLinearMap ∧ OpenCell F (expPoint red x).val n ∧
      let H := moving_group F n
      (Hull.scheme H).Reductive ∧ IsLevi (Hull.incl H) ∧ NegatedRoots d v (Hull.incl H) ∧
      ∀ {B : Type} [CommRing B] [Algebra K B] [Algebra.FiniteType K B]
        {L : AffineGroup K B} (ι : L.Hom G) (redL : L.Reductive), NegatedRoots d v ι →
        IsLevi ι ∧
        (∃! u : L.Isomorphism (Hull.scheme H),
          (Hull.incl H).comp u.hom = ι ∧ ι.comp u.inv = Hull.incl H) ∧
        ∀ {J : L.Flag} (a : J.Data),
          List.TFAE [OpenOrbitRational red x, OpenExpIso red x, FixesKernelAt red x,
            TypeAC a ∧ EtaleCover (Commutator.group redL), GoodAt red d (orbitAction red x),
            OrbitAbstract red x, OrbitStable red x, OrbitContract red x,
            EqualSchemeStabilizers red x, StableGood (G.separating_of_smooth red.smooth) d
              (orbitAction red x) (inclusion K (Coord x.property))] := by
  obtain ⟨n,v,hn,ho,hv⟩ := PhaseTwo.theoremD_label red d x
  obtain ⟨r,h,g⟩ := moving red d x hn ho
  refine ⟨v,⟨n,hn,ho,r,h,g,?_⟩,?_⟩
  · intro B _ _ _ L ι redL hl
    obtain ⟨hi,hu⟩ := presentation red d x hn ho redL hl
    exact ⟨hi,hu,fun a => (DLevi.theoremD_orbit red d x hn ho redL hl a).2⟩
  rintro w ⟨m,hm,hc,_⟩
  exact (hv m w hm hc).symm


end
end PhaseTwo.DLevi
