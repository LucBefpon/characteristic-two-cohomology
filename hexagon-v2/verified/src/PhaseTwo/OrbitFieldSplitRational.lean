import PhaseTwo.OrbitFieldSplitData
import PhaseTwo.OrbitFieldIdeal

/-! # All rational orbit ideals and all geometrically reduced restrictions -/

namespace PhaseTwo.OrbitFieldSplit
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.AlgebraAction
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 600000
variable {K A B L C : Type} [Field K] [CommRing A] [Algebra K A] {G : AffineGroup K A}
    [Field L] [Algebra K L] [CommRing B] [Algebra K B] [CommRing C] [Algebra L C]
    {j : B →+* C} {X : G.AlgebraAction B} {Y : (G.extendField L).AlgebraAction C}
    {S : ↥X.lieInvariants →+ ↥X.lieInvariants}

/-- The orbit ideal of a rational point is defined over the ground field
in the strong sense of equality of extended ideals. -/
theorem IsGeometric.rational (w : Scalar.Extends K L j) (hw : FieldTest.Compatible w X Y)
    (p : B →ₐ[K] K) : IsGeometric j Y (RingHom.ker (X.orbitAt p).toRingHom) :=
  ⟨_,OrbitField.ideal_base w hw p⟩

theorem Simultaneous.rational (h : Simultaneous X j Y S) (p : B →ₐ[K] K)
    (x : X.lieInvariants) (hx : X.orbitAt p x.val = 0) : X.orbitAt p (S x).val = 0 :=
  h.geometric (IsGeometric.rational h.scalar h.compatible p) x hx
end
end PhaseTwo.OrbitFieldSplit
