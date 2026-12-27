import PhaseTwo.ManuscriptTableSpConj
import PhaseTwo.ManuscriptTableSpRow

/-! # §9, Weyl conjugacy and the actual involutive lifts -/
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

variable {u : F.P ≃ₗ[ℤ] F.P} {m : G.Point K}

/-- Weyl conjugacy transports the actual involutive lifts. -/
theorem WeylConjugate.lifts (red : G.Reductive) (hw : WeylConjugate d w u)
    (hn : F.Implements n w.toLinearMap) (hm : F.Implements m u.toLinearMap)
    (hi : n^2 = 1) (hj : m^2 = 1) : IsConj n m := by
  obtain ⟨g,v,hg,he⟩ := hw.implemented
  have ht : v.toLinearMap * w.toLinearMap * v.symm.toLinearMap = u.toLinearMap := by
    apply LinearMap.ext
    intro x
    change v (w (v.symm x)) = u x
    rw [he,v.apply_symm_apply]
  have hh : F.Implements (g*n*g⁻¹) u.toLinearMap := by
    rw [← ht]
    exact (hg.mul hn).mul hg.inv_equiv
  have hc : IsConj n (g*n*g⁻¹) := isConj_iff.mpr ⟨g,rfl⟩
  exact hc.trans (conjugate_lifts red d hh hm (conjugate_inv ((invol_iff _).mp hi) hc)
    ((invol_iff _).mp hj))

/-- The only involutive lift of the identity action is the identity. -/
theorem trivial_lift (red : G.Reductive) (d : F.Data)
    (hn : F.Implements n w.toLinearMap) (hi : n^2 = 1)
    (he : w = LinearEquiv.refl ℤ F.P) : n = 1 := by
  have hu : F.Implements 1 w.toLinearMap := by rw [he]; exact Implements.one
  obtain ⟨t,_,ht⟩ := conjugate_lifts_by_torus red d hn hu ((invol_iff _).mp hi) inv_one
  rwa [mul_one,mul_inv_cancel,eq_comm] at ht

end Sp

end
end PhaseTwo.ManuscriptTable
