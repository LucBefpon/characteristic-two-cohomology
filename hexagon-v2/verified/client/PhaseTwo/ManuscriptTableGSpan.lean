import PhaseTwo.ManuscriptTableGMove
import PhaseTwo.ManuscriptTableGBrackets

/-!
# Nonzero short-root directions

The highest-root string gives one nonzero coefficient. Reflection in
the long simple root supplies the other. These span the two remaining
weight lines because the corresponding weight spaces have dimension one.
-/

noncomputable section
namespace PhaseTwo.ManuscriptTable.GTwo

open CharTwo CharTwo.Lattice CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.AffineGroup.AlgebraAction CharTwo.Extension.Integration CharTwo.Extension.Splitting
open CharTwo.AstraSprint.Orbit CharTwo.Extension.OrbitGeometry CharTwo.Vertex
open CharTwo.Extension.WeylInvolutions CharTwo.Local.Jet CharTwo.Symbol.Jets
open _root_.PhaseTwo.Orbit _root_.PhaseTwo.Rep _root_.PhaseTwo.Chart Module

set_option autoImplicit false
set_option maxHeartbeats 220000
set_option synthInstance.maxHeartbeats 50000

variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K] [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] {G : AffineGroup K A} {n : G.Point K}
    {F : G.Flag} {d : F.Data} {w : F.P ≃ₗ[ℤ] F.P}

open CharTwo.Extension CharTwo.Extension.FaceData CharTwo.Extension.FaceCartan
open CharTwo.AstraSprint.Levi CharTwo.AstraSprint.Lines
open _root_.PhaseTwo.Interval _root_.PhaseTwo.Span
open CharTwo.DegreeTable CharTwo.G2SL4
open _root_.PhaseTwo.ManuscriptOrbit

variable (ht : HasType d typeG2)

namespace SemisimpleClass

variable {p : d.RootGroups} {z : Kˣ} {a : F.P} {x : G.lie}

theorem theta_nonzero (red : G.Reductive) (h : p.RootSpaces) :
    G.model.ad (rootVec p (rt ht (-3) (-2))) (rootVec p (rt ht 2 1)) ≠ 0 := by
  have he := dominant_theta ht red
  have hγ := (d.mem_signedRoots _).mpr (Or.inl (short_root ht red))
  have hp : Lattice.pair (rt ht 2 1) (d.coroot (rt ht 3 2)) = 1 :=
    pair_theta ht red 2 1
  have hu : rt ht 3 2 + rt ht 2 1 ∉ d.roots := by
    rw [plus,positive ht red]
    unfold Positive
    decide
  rw [show rt ht (-3) (-2) = -rt ht 3 2 from (neg ht 3 2).symm,
    rootVec_neg_pos h.support.signed p he.root]
  intro hz
  exact rootVec_ne h hγ (he.single_injective hp hu (rootVec_weight h.support.signed p hγ)
    (p := p) hz)

theorem long_nonzero (red : G.Reductive) (h : p.RootSpaces) {j : ℤ}
    (hj : j = -1 ∨ j = -2) :
    G.model.ad (rootVec p (rt ht (-3) j)) (rootVec p (rt ht 2 1)) ≠ 0 := by
  rcases hj with rfl | rfl
  · have hγ := (d.mem_signedRoots _).mpr (Or.inl (short_root ht red))
    have hδ : rt ht (-3) (-1) ∈ d.signedRoots := by
      rw [signed ht red]
      unfold Positive
      decide
    let r := p.root _ (ht.simple_mem_roots 1)
    let u := rootReflectionEquiv d (ht.simple_mem_roots 1)
    have hi : F.Implements r.n u.toLinearMap := r.implements
    have hu : ∀ β ∈ d.signedRoots, u β ∈ d.signedRoots :=
      fun _ hb => h.support.signed.reflect (ht.simple_mem_roots 1) hb
    have h₁ : u (rt ht (-3) (-1)) = rt ht (-3) (-2) := refl₁ ht (-3) (-1)
    have h₂ : u (rt ht 2 1) = rt ht 2 1 := refl₁ ht 2 1
    rw [ad_rootVec_ne_zero_iff_weyl h hi hu hδ hγ,h₁,h₂]
    exact theta_nonzero ht red h
  exact theta_nonzero ht red h

theorem middle (red : G.Reductive) (h : p.RootSpaces) (h₃ : z^3 = 1) {j : ℤ}
    (hj : j = -1 ∨ j = -2) (hx : F.T.Weight (rt ht (-1) (j+1)) x) :
    x ∈ space F ((p.root _ (short_root ht red)).minus.u 1) (toral ht z) := by
  have hγ := (d.mem_signedRoots _).mpr (Or.inl (short_root ht red))
  have hδ : rt ht (-3) j ∈ d.signedRoots := by
    rw [signed ht red]
    unfold Positive
    omega
  have hw := rootVec_weight h.support.signed p hδ
  have hv := hw.ad (rootVec_weight h.support.signed p hγ)
  rw [plus,show (-3 : ℤ) + 2 = -1 by decide] at hv
  have hn := long_nonzero ht red h hj
  have hr : rt ht (-1) (j+1) ∈ d.signedRoots := by
    rw [signed ht red]
    unfold Positive
    omega
  obtain ⟨c,rfl⟩ := h.multiple (d.signedRoot_ne ⟨_,hr⟩) hv hn hx
  rw [rootVec_of_pos p (short_root ht red)]
  exact (space _ _ _).smul_mem c (long_linear ht _ red h h₃ hj hw)

end SemisimpleClass
end PhaseTwo.ManuscriptTable.GTwo
