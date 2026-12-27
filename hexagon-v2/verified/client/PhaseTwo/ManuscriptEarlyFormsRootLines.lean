import PhaseTwo.ManuscriptEarlyFormsRootCartan

/-! # Tangent directions in the root and attracting subgroups -/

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

variable [Infinite L]

namespace Parameter
variable (p : D.Parameter a) {U : Subgroup (H.Point L)}


theorem in_group (hp : ∀ t, p.u t ∈ U) (c : L) :
    c • vector p ∈ velocities U := by
  refine ⟨_,p.parametrized,?_,fun b => ?_⟩
  · rintro _ ⟨x,rfl⟩
    exact hp x
  · rw [smul_smul]
    exact ⟨_,velocity p _,fun _ => ⟨_,rfl⟩⟩

theorem root_velocity (h : Geometry E) (ha : a ∈ E.signedRoots) :
    vector p ∈ velocities (h.roots ha) := by
  simpa only [one_smul] using in_group p (U := h.roots ha) (h.member p) 1

theorem attracts (h : 0 < Lattice.pair a η) (c : L) :
    c • vector p ∈ velocities (D.attracting η) :=
  in_group p (p.contracted _ h) c

theorem repels (h : Lattice.pair a η < 0) (c : L) :
    c • vector p ∈ velocities (D.attracting (-η)) := by
  apply attracts p
  simpa only [Lattice.pair,Pi.neg_apply,mul_neg,Finset.sum_neg_distrib,neg_pos] using h

end Parameter

end
end PhaseTwo.Manuscript.Forms
