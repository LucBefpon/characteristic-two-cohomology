import RealizationDimension
import RealizationParameter
import RealizationClassification
import CharTwo.SymbolIndexRoots

/-! # The target longest element reverses the positive system

Opposite point Borels have precisely the torus in common. The
characteristic-zero parameter criterion turns this fact into a test
on the tangent weights. A realized positive-system automorphism must
then fix every highest weight and hence the full lattice.
-/

noncomputable section
namespace PhaseTwo.Manuscript.Forms.Geometry

open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Symbol CharTwo.Lattice PhaseTwo.Manuscript.Forms.Realization
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {L B : Type} [Field L] [CommRing B] [Algebra L B] {H : AffineGroup L B}
  {D : H.Flag} {E : D.Data} {a : D.P} {v : H.lie}
  [CharZero L] [IsAlgClosed L] [Algebra.FiniteType L B] [IsDomain B]
  (g : Geometry E)
include g

theorem plusParameter (ha : a ∈ E.roots) (p : D.Parameter a) (t : L) : p.u t ∈ D.plus :=
  parameterInside g.separating p D.positive.1.1 (g.plusTangent ha (parameterWeight p)) t

theorem upper_le : Forms.upper E ≤ D.plus.toSubmonoid := by
  apply Submonoid.closure_le.mpr
  rintro _ ⟨_,ha,p,t,rfl⟩
  exact g.plusParameter ha p t

theorem negativeOfMinus (ha : a ≠ 0) (hv : D.T.Weight a v) (hn : v ≠ 0)
    (hm : v ∈ subgroupLie D.minus) : -a ∈ E.roots := by
  rcases g.support a ha v hn hv with h|h
  · obtain ⟨p,rfl⟩ := g.lift (g.positive h) hv
    have ht : Forms.Parameter.vector p ∈ subgroupLie D.T.τ.range := by
      apply parameterIn
      intro t
      rw [← D.opposite]
      exact ⟨g.plusParameter h p t,parameterInside g.separating p D.negative.1.1 hm t⟩
    exact (ha (hv.unique (D.T.tangent_weight_zero ht) hn)).elim
  exact h

theorem inverseNegative (ha : a ∈ E.roots) : -E.w₀.symm a ∈ E.roots := by
  obtain ⟨z,hz,hw⟩ := E.longest
  obtain ⟨ha0,v,hv,hn,ht⟩ := (E.positive _).mp ha
  have hi : D.Implements z⁻¹ E.w₀.symm.toLinearMap :=
    Implements.inv_equiv (show D.Implements z E.w₀.toLinearMap from hw)
  apply g.negativeOfMinus (E.w₀.symm.map_ne_zero_iff.mpr ha0)
    (hi.adjoint ht) ((localAdEquiv z⁻¹).map_ne_zero_iff.mpr hn)
  intro x hx
  rw [localAd,inv_inv,Hom.tangent_apply]
  apply hv
  intro u hu
  rw [← Hom.point_eval,conjugate_at]
  exact hx _ ((hz u).mp hu)

theorem fixesPositive {z : H.Point L} {w : D.P ≃ₗ[ℤ] D.P} (hz : D.Implements z w.toLinearMap)
    (h : ∀ a ∈ E.roots, w a ∈ E.roots) (x : D.P) : w x = x := by
  refine g.support.signed.fix_all (w := w.toLinearMap) (fun a ha => ?_) x
  obtain ⟨M,_,_,_,V,v,hv,hs⟩ := g.irreducible ha
  have nz (u : H.Point L) {m : M} (hn : m ≠ 0) : V.onPoints u m ≠ 0 := by
    intro he
    have hh := congrArg (V.onPoints u⁻¹) he
    rw [← mul_apply_eq_comp,← map_mul,inv_mul_cancel,map_one,one_apply_eq_self,map_zero] at hh
    exact hn hh
  have ht : Highest E V (w a) (V.onPoints z v) := by
    refine ⟨nz _ hv.nonzero,hz.weight (d := E) hv.weight,?_⟩
    intro b y hy hn
    have hm := hv.top _ _ (hz.inv_equiv.weight (d := E) hy) (nz _ hn)
    have step {r : D.P} (hr : r ∈ AddSubmonoid.closure (E.roots : Set D.P)) :
        w r ∈ AddSubmonoid.closure (E.roots : Set D.P) := by
      induction hr using AddSubmonoid.closure_induction with
      | mem r hr => exact AddSubmonoid.subset_closure (h r hr)
      | zero => rw [map_zero];exact AddSubmonoid.zero_mem _
      | add r s _ _ hr hs => rw [map_add];exact AddSubmonoid.add_mem _ hr hs
    simpa only [LinearEquiv.coe_coe,map_sub,LinearEquiv.apply_symm_apply] using step hm
  exact hv.fixedWeight g hs (fun _ => ht.fixed g.support.positive) ht.nonzero ht.weight

#print axioms upper_le
#print axioms inverseNegative
#print axioms fixesPositive

end PhaseTwo.Manuscript.Forms.Geometry
