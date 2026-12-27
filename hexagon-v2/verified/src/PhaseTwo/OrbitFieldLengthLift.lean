import PhaseTwo.OrbitFieldIdeal
import CharTwo.ScalarTate

/-! # Lifting rational marks and their infinitesimal neighborhoods -/

namespace PhaseTwo.OrbitFieldLength
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.AlgebraAction
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 820000
variable {K B L C : Type} [Field K] [CommRing B] [Algebra K B]
    [Field L] [Algebra K L] [CommRing C] [Algebra L C]
    {j : B →+* C} (h : Scalar.Extends K L j) (p : B →ₐ[K] K)

def lift : C →ₐ[L] L :=
  FieldTest.lift h ((Algebra.ofId K L).comp p)

theorem lift_apply (b : B) : lift h p (j b) = algebraMap K L (p b) :=
  FieldTest.lift_apply h ((Algebra.ofId K L).comp p) b

theorem ideal_base : (RingHom.ker p).map j = RingHom.ker (lift h p) :=
  OrbitField.kernel_map h (Scalar.Extends.field K L) p (lift h p) (lift_apply h p)

theorem power_base (n : ℕ) :
    ((RingHom.ker p)^n).map j = (RingHom.ker (lift h p))^n := by
  rw [Ideal.map_pow,ideal_base h]
end
end PhaseTwo.OrbitFieldLength
