import PhaseTwo.ManuscriptTableSpRows

/-! # §9, different differential ranks for the four-dimensional orbits -/
namespace PhaseTwo.ManuscriptTable
noncomputable section

open CharTwo CharTwo.Lattice CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.AffineGroup.AlgebraAction CharTwo.Extension.Integration CharTwo.Extension.Splitting
open CharTwo.AstraSprint.Orbit CharTwo.Extension.OrbitGeometry CharTwo.Vertex
open CharTwo.Extension.WeylInvolutions CharTwo.Local.Jet CharTwo.Symbol.Jets
open _root_.PhaseTwo.Orbit _root_.PhaseTwo.Rep _root_.PhaseTwo.Chart Module

set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 160000

variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K] [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] {G : AffineGroup K A} {n : G.Point K}
    {F : G.Flag} {d : F.Data} {w : F.P ≃ₗ[ℤ] F.P}

open CharTwo.Extension CharTwo.Extension.FaceData CharTwo.Extension.FaceCartan
open CharTwo.AstraSprint.Levi CharTwo.AstraSprint.Lines
open _root_.PhaseTwo.ManuscriptOrbit
open _root_.PhaseTwo.Interval _root_.PhaseTwo.Span

universe v

namespace Sp

namespace Based
variable (B : Based d)

variable (red : G.Reductive)

/-- The coincidence in dimension does not identify the two orbits.
Both differentials distinguish the two classes, for all choices of
the lifts and the matching Lie points. -/
theorem four_dimensional {b : G.Point K} {x y : Null G}
    (hn : F.Implements n B.long.toLinearMap) (hi : n^2 = 1)
    (hb : F.Implements b B.short.toLinearMap) (hj : b^2 = 1)
    (hx : IsConj (expPoint red x).val n) (hy : IsConj (expPoint red y).val b) :
    ringKrullDim (Coord x.property) = 4 ∧ ringKrullDim (Coord y.property) = 4 ∧
    ringKrullDim (GroupCoord red x) = 4 ∧ ringKrullDim (GroupCoord red y) = 4 ∧
    finrank K ((G.involutionAction red.smooth).orbitDifferential (involutionEval n hi)).range = 3 ∧
    finrank K ((G.involutionAction red.smooth).orbitDifferential (involutionEval b hj)).range = 4 ∧
    finrank K ((G.coneAction red.smooth).orbitDifferential (coneEval x.val x.property)).range = 3 ∧
    finrank K ((G.coneAction red.smooth).orbitDifferential (coneEval y.val y.property)).range = 4 ∧
    ¬ IsConj n b ∧ ∀ g : G.Point K, x.val ≠ localAd g y.val := by
  have hl := long_row.{0} B red
  have hs := short_row.{0} B red
  have h₁ := dimension_of_pair red d hn hi x hx
  have h₂ := dimension_of_pair red d hb hj y hy
  rw [hl.pairs,hl.minus,hl.obstruction,hl.differential] at h₁
  rw [hs.pairs,hs.minus,hs.obstruction,hs.differential] at h₂
  norm_num at h₁ h₂
  refine ⟨h₁.1,h₂.1,h₁.2.1,h₂.2.1,h₁.2.2.2,h₂.2.2.2,h₁.2.2.1,h₂.2.2.1,?_,?_⟩
  · intro he
    have ht := involution_rank_conjugate red.smooth hi hj he
    rw [h₁.2.2.2,h₂.2.2.2] at ht
    contradiction
  intro g he
  have ht := cone_rank_conjugate red.smooth x.property y.property g he
  rw [h₁.2.2.1,h₂.2.2.1] at ht
  contradiction

end Based

end Sp

end
end PhaseTwo.ManuscriptTable
