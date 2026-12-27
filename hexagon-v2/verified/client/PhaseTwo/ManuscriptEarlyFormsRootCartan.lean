import PhaseTwo.ManuscriptEarlyFormsRootLift
import CharTwo.SymbolRankOneGauss

/-! # A complex Cartan and all its nonzero adjoint weights -/

namespace PhaseTwo.Manuscript.Forms
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Lattice CharTwo.Symbol
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {L B : Type} [Field L] [CommRing B] [Algebra L B] {H : AffineGroup L B}
  {D : H.Flag} {E : D.Data}

variable {a : D.P} {η : D.Y} {g : H.Point L}
open scoped Pointwise

/-- T is a Cartan torus and the specified signed roots are the complete
nonzero weight set for its adjoint action. No multiplicities are assumed. -/
structure Cartan (E : D.Data) : Prop where
  central : D.T.SelfCentralizing
  support : E.RootSupport

structure Geometry (E : D.Data) : Prop extends Cartan E where
  smooth : H.Smooth
  separating : H.separating
  reduced : E.NoDouble

namespace Geometry
open Point
variable [Infinite L] (h : Geometry E)

include h in
theorem lift {v : H.lie} (ha : a ∈ E.signedRoots) (hw : D.T.Weight a v) :
    ∃ p : D.Parameter a, Parameter.vector p = v :=
  integrate E h.smooth h.separating h.support h.reduced ha hw

def roots (h : Geometry E) {a : D.P} (ha : a ∈ E.signedRoots) : Subgroup (H.Point L) where
  carrier := {g | ∃ p : D.Parameter a, p.u 1 = g}
  one_mem' := by
    let k : Path.Scaled D a (1 : H.Point (Polynomial L)) := {
      center := map_one _
      scaling := fun t x => by rw [map_one,map_one,mul_one,mul_inv_cancel] }
    exact ⟨k.parameter h.support h.reduced ha,map_one _⟩
  mul_mem' := by
    rintro _ _ ⟨p,rfl⟩ ⟨q,rfl⟩
    refine ⟨(p.scaled.mul q.scaled).parameter h.support h.reduced ha,?_⟩
    change specializeAt (1:L) (p.path * q.path) = _
    rw [map_mul,p.path_at,q.path_at]
  inv_mem' := by
    rintro _ ⟨p,rfl⟩
    refine ⟨p.stretch (-1),?_⟩
    change p.u (-1*1) = _
    rw [mul_one,Parameter.inv]

theorem member {ha : a ∈ E.signedRoots} (p : D.Parameter a) (x : L) :
    p.u x ∈ h.roots ha :=
  ⟨p.stretch x,show p.u (x*1) = p.u x by rw [mul_one]⟩

omit [Infinite L] in
theorem positive (_h : Geometry E) (ha : a ∈ E.roots) : a ∈ E.signedRoots :=
  (E.mem_signedRoots _).mpr (.inl ha)

omit [Infinite L] in
theorem negative (_h : Geometry E) (ha : a ∈ E.roots) : -a ∈ E.signedRoots :=
  (E.mem_signedRoots _).mpr (.inr (by simpa only [neg_neg] using ha))

abbrev upper (h : Geometry E) (a : D.P) (ha : a ∈ E.roots) := h.roots (h.positive ha)
abbrev lower (h : Geometry E) (a : D.P) (ha : a ∈ E.roots) := h.roots (h.negative ha)

end Geometry

end
end PhaseTwo.Manuscript.Forms
