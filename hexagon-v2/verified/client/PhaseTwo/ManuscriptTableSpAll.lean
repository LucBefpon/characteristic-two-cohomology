import PhaseTwo.ManuscriptTableSpRealized
import PhaseTwo.ManuscriptTableSpRepresentatives

/-! # §9, the Sp₄ rows and the two four-dimensional orbits -/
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

open CharTwo.Extension CharTwo.Extension.FaceData CharTwo.Extension.FaceCartan
open CharTwo.AstraSprint.Levi CharTwo.AstraSprint.Lines
open _root_.PhaseTwo.ManuscriptOrbit
open _root_.PhaseTwo.Interval _root_.PhaseTwo.Span

universe v

open CharTwo.Sp4

namespace Sp

variable (K : Type) [Field K] [CharP K 2] [IsAlgClosed K]

/-- The Sp₄ part of the displayed table after Corollary 9.3.
The numeric columns are p, r, a, orbit dimension and differential rank.
Every Realized entry has zero obstruction count. -/
theorem sp4 :
    Table.{v} (Sp4.reductive K) (concrete K) ∧
    Realized.{v} (Sp4.reductive K) (stdData K) (concrete K).long
      {α₂} 3 1 0 4 3 {ω₁} (longPt K) ∧
    Realized.{v} (Sp4.reductive K) (stdData K) (concrete K).short
      {α₁} 3 1 1 4 4 {ω₂} (shortPt K) ∧
    Realized.{v} (Sp4.reductive K) (stdData K) w0Equiv
      ∅ 4 2 0 6 4 {ω₁,ω₂} (JPt K) := by
  obtain ⟨t,hl,hs,hw⟩ := sp4_table.{v} K
  obtain ⟨h₁,h₂,h₃⟩ := t.nonidentity
  exact ⟨t,hl.realized h₁ (long_implements K) (long_sq K),
    hs.realized h₂ (short_implements K) (short_sq K),
    hw.realized h₃ (longest_implements K) (longest_sq K)⟩

/-- No two of these three involutions are conjugate. -/
theorem sp4_distinct : ¬ IsConj (longPt K) (shortPt K) ∧
    ¬ IsConj (longPt K) (JPt K) ∧ ¬ IsConj (shortPt K) (JPt K) :=
  (concrete K).distinct_orbits (Sp4.reductive K) (long_implements K) (long_sq K)
    (short_implements K) (short_sq K) (longest_implements K) (longest_sq K)

theorem sp4_involutions (y : (group K).Point K) (hy : y^2 = 1) (hne : y ≠ 1) :
    IsConj y (longPt K) ∨ IsConj y (shortPt K) ∨ IsConj y (JPt K) :=
  (concrete K).group_orbits (Sp4.reductive K) (long_implements K) (long_sq K)
    (short_implements K) (short_sq K) (longest_implements K) (longest_sq K) y hy hne

theorem sp4_lie (x : Null (group K)) (hne : x.val ≠ 0) :
    (∃ g : (group K).Point K,
      x.val = localAd g (psiPoint (Sp4.reductive K) ⟨longPt K,long_sq K⟩).val) ∨
    (∃ g : (group K).Point K,
      x.val = localAd g (psiPoint (Sp4.reductive K) ⟨shortPt K,short_sq K⟩).val) ∨
    (∃ g : (group K).Point K,
      x.val = localAd g (psiPoint (Sp4.reductive K) ⟨JPt K,longest_sq K⟩).val) :=
  (concrete K).lie_orbits (Sp4.reductive K) (long_implements K) (long_sq K)
    (short_implements K) (short_sq K) (longest_implements K) (longest_sq K) x hne

/-- The last numerical column, for both operators in each row. -/
theorem sp4_ranks :
    let x := psiPoint (Sp4.reductive K) ⟨longPt K,long_sq K⟩
    let y := psiPoint (Sp4.reductive K) ⟨shortPt K,short_sq K⟩
    let z := psiPoint (Sp4.reductive K) ⟨JPt K,longest_sq K⟩
    (finrank K (LinearMap.id - localAd (longPt K)).range = 3 ∧
      finrank K ((group K).model.ad x.val).range = 3) ∧
    (finrank K (LinearMap.id - localAd (shortPt K)).range = 4 ∧
      finrank K ((group K).model.ad y.val).range = 4) ∧
    (finrank K (LinearMap.id - localAd (JPt K)).range = 4 ∧
      finrank K ((group K).model.ad z.val).range = 4) := by
  obtain ⟨_,h₁,h₂,h₃⟩ := sp4.{0} K
  exact ⟨h₁.D_y,h₂.D_y,h₃.D_y⟩

end Sp

end
end PhaseTwo.ManuscriptTable
