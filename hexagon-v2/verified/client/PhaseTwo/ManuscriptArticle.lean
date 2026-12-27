import PhaseTwo.ManuscriptWitnesses
import PhaseTwo.ManuscriptRefinements
import PhaseTwo.DLeviAll

/-!
# Theorems A–D and Corollary 7.5 together

The ground field of `main` is arbitrary of characteristic two. In
particular `evaluation` and `absolute` have no algebraic closedness
hypothesis. The additional instance on `geometric` controls precisely
the remaining assertions. Flags and root data exist for each group.
-/

namespace PhaseTwo.Manuscript
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Extension.Rigidity CharTwo.AstraSprint.Levi
open LeviCheck.Position PhaseTwo.DLevi
open _root_.PhaseTwo.Rep
open CharTwo.Extension.Splitting CharTwo.Extension.Integration
open CharTwo.ExtensionA204.IntegrationDischarge CharTwo.Extension.WeylInvolutions
open CharTwo.Extension.OrbitGeometry CharTwo.AstraSprint.TheoremD CharTwo.AstraSprint.Lines
open CharTwo.AstraSprint.Orbit CharTwo.PhaseTwo.AC
open _root_.PhaseTwo.Orbit _root_.PhaseTwo.Criteria _root_.PhaseTwo.DerivedCover
open _root_.PhaseTwo.DRefine
set_option autoImplicit false
set_option maxHeartbeats 1200000
universe u

variable (K : Type) [Field K] [CharP K 2]

/-- Refinements after D. The open orbit determines the Weyl element.
The tests hold for every presentation of its Levi with the indicated
roots, and every choice of flag on that Levi. -/
def PairedTests {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K]
    [CommRing A] [Algebra K A] [Algebra.FiniteType K A] {G : AffineGroup K A}
    (red : G.Reductive) {F : G.Flag} (d : F.Data) (x : Null G) : Prop :=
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
              (orbitAction red x) (inclusion K (Coord x.property))]

structure GeometricStatements [IsAlgClosed K] : Prop where
  weights : Weights K
  refined : ∀ {A : Type} [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
      (G : AffineGroup K A) (red : G.Reductive), Refinements red ∧ AllLocal red
  groups : ∀ {A : Type} [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
      (G : AffineGroup K A) (red : G.Reductive),
    Integration red ∧ Nonempty G.Flag ∧
    ∀ F : G.Flag, Nonempty F.Data ∧ ∀ d : F.Data,
      Closures.{u} red d ∧ ∀ x, PairedTests red d x

structure Statements : Prop where
  evaluation : Evaluation.{u} K
  levi : ∀ {A : Type} [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
      (G : AffineGroup K A), G.Reductive → LeviTests G
  absolute : ∀ {A : Type} [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
      (G : AffineGroup K A) (red : G.Reductive),
    DerivedCover.Absolute red ↔ Nonempty (G.Involutions ≃ₐ[K] G.Cone)
  geometric : ∀ [IsAlgClosed K], GeometricStatements.{u} K

theorem main : Statements.{u} K := by
  refine ⟨theoremA K,fun _ red => leviTests red,fun _ red => theoremD_field red,?_⟩
  intro _
  refine ⟨theoremB K,fun _ red => ⟨refinements red,allLocal red⟩,?_⟩
  intro A _ _ _ G red
  obtain ⟨hf,hd⟩ := theoremC.{u} red
  exact ⟨theoremD red,hf,fun F =>
    ⟨(hd F).1,fun d => ⟨(hd F).2 d,DLevi.all_orbits red d⟩⟩⟩

end
end PhaseTwo.Manuscript
