import PhaseTwo.OrbitFieldChainCanonical
import PhaseTwo.KernelFieldSquares

/-! # The two canonical subgroups coincide for rationally paired marks -/

namespace PhaseTwo.OrbitFieldChain
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.AlgebraAction
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 820000
variable {K A B : Type} [Field K] [CommRing A] [Algebra K A] {G : AffineGroup K A}
    [CommRing B] [Algebra K B]
open Algebra.TensorProduct Orbit
open CharTwo.AstraSprint.Orbit CharTwo.AstraSprint.Lines CharTwo.Extension.Integration
open CharTwo.Extension.TangentAndRees CharTwo.Extension.OrbitGeometry LineField
variable [CharP K 2] [Algebra.FiniteType K A] {red : G.Reductive}
open SquarePair
variable {p : G.Cone →ₐ[K] K} {q : G.Involutions →ₐ[K] K} (h : Paired red p q)
include h


theorem paired_radical :
    ((G.coneAction red.smooth).schemeStabilizer p).ideal.radical =
      ((G.involutionAction red.smooth).schemeStabilizer q).ideal.radical := by
  obtain ⟨x,rfl⟩ := (nullPoints G).surjective p
  obtain ⟨y,rfl⟩ := G.involutionPoints.symm.surjective q
  exact KernelField.same_radical red (x := x) (y := y) h

theorem paired_geometric :
    Geometric (G.coneAction red.smooth) p ↔ Geometric (G.involutionAction red.smooth) q := by
  rw [Geometric,Geometric,paired_radical h]

theorem paired_subgroup :
    twistSubgroup (G.coneAction red.smooth) p = twistSubgroup (G.involutionAction red.smooth) q :=
  (cone_integral red p).same (group_integral red q) (paired_radical h)

theorem paired_twist :
    twistRight (G.coneAction red.smooth) p = twistRight (G.involutionAction red.smooth) q := by
  rw [twistRight,twistRight,paired_subgroup h]

theorem paired_invariant :
    invariant (G.coneAction red.smooth) p = invariant (G.involutionAction red.smooth) q := by
  rw [(cone red p).twist,(group red q).twist,paired_twist h]

/-- A single ground image of both restrictions, tested on all algebras,
including those which are not reduced. -/
theorem paired_chain :
    let T := twistSubgroup (G.coneAction red.smooth) p
    T = twistSubgroup (G.involutionAction red.smooth) q ∧
    T.scheme.Smooth ∧ T.scheme.GeometricallyConnected ∧
    ∀ a, (G.relativeFrobenius.pull a ∈ invariant (G.coneAction red.smooth) p ↔
      T.incl.RightFixed a) ∧
      (G.relativeFrobenius.pull a ∈ invariant (G.involutionAction red.smooth) q ↔
        T.incl.RightFixed a) := by
  refine ⟨paired_subgroup h,(cone_image red p).1,
    (cone_image red p).2.1,fun a => ⟨(cone red p).twist_mem a,?_⟩⟩
  rw [← paired_invariant h]
  exact (cone red p).twist_mem a

end
end PhaseTwo.OrbitFieldChain
