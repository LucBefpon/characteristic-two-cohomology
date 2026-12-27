import PhaseTwo.DRefineCriterion
import PhaseTwo.DRefineNormalization
import PhaseTwo.DRefineStable

/-! # Full Theorem D with a single flag and the unique normalized action -/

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
variable [IsAlgClosed K] {F : G.Flag}


/-- A finite or countable good filtration with actual rational quotient
actions and strictly increasing stages until the whole module is reached. -/
def GoodAt (red : G.Reductive) (d : F.Data) {B : Type} [CommRing B] [Algebra K B]
    (Y : G.AlgebraAction B) : Prop :=
  ∃ J : d.GoodFiltration Y, StrictToEnd J ∧ J.Rational (G.separating_of_smooth red.smooth)

theorem goodAt_iff (red : G.Reductive) (d : F.Data) {B : Type} [CommRing B] [Algebra K B]
    (Y : G.AlgebraAction B) :
    GoodAt red d Y ↔ Nonempty (d.GoodFiltration Y) :=
  (strict_good_iff (G.separating_of_smooth red.smooth)).symm

/-- The first six tests follow the printed order. No action on the
normalization, intermediate ring, or denominator is part of the input. -/
theorem theoremD (red : G.Reductive) (d : F.Data) :
    letI := (paired_domains red).1
    letI := (paired_domains red).2
    List.TFAE [
      FunctionFieldMap (G.involutionAction red.smooth) (G.coneAction red.smooth) ∨
        FunctionFieldMap (G.coneAction red.smooth) (G.involutionAction red.smooth),
      ∃ e : G.Involutions ≃ₐ[K] G.Cone, ∀ x : Null G,
        involutionEval (expPoint red x).1 (expPoint red x).2 =
          (coneEval x.1 x.2).comp e.toAlgHom,
      ExpActsTriviallyOnKerAd red,
      TypeAC d ∧ EtaleCover (Commutator.group red),
      GoodAt red d (G.coneAction red.smooth) ∨ GoodAt red d (coneAction red),
      AbstractVarietyIso K G,
      StableAbstractVarietyIso K G,
      A1Contractible K G.Involutions,
      StableGood (G.separating_of_smooth red.smooth) d (coneAction red) (inclusion K G.Cone),
      GoodAt red d (coneAction red),
      ∃ x, DenseConeOrbit red x ∧ FixesKernelAt red x] := by
  let := (paired_domains red).1
  let := (paired_domains red).2
  obtain ⟨Z,hZ,t⟩ := theoremD_scheme red d
  have he : Z = coneAction red := (cone_eq_iff red).mp (Equivariant.on_act hZ.equivariant)
  subst Z
  rw [← geometric_at red d,goodAt_iff red d,goodAt_iff red d,stable_good_iff]
  exact t

end
end PhaseTwo.DRefine
