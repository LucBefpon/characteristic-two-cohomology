import SpinVacuumRows
import PhaseTwo.ManuscriptLateSpinScalar

/-!
# The scalar square in the precise ordinary rank coordinates
-/
namespace PhaseTwo.ManuscriptLate.SpinComparison.Clifford
noncomputable section
open SO (Space Index End form Tail)
open Minors (Letter e f)
set_option autoImplicit false
set_option maxHeartbeats 960000
set_option synthInstance.maxHeartbeats 140000
open CharTwo.ExtensionA204.ConcreteExamples
variable {n : ℕ} {alt : Bool} {R : Type} [CommRing R]
namespace Vacuum
variable {i j : Fin n} {X : Mat n R} {T : End n alt R}

variable [CharP R 2]

theorem singleton_term (h : Tangent X T) (i : Fin n) :
    X (base n) (single i) * X (single i) (base n) = SO.vector T (e i) * SO.vector T (f i) := by
  rw [single,row h (show base n i = false from rfl),col h (show base n i = false from rfl),
    phi_tail,phi_tail]

theorem pair_term (h : Tangent X T) (hij : i < j) :
    X (base n) (pair i j) * X (pair i j) (base n) =
      SO.matrix T (e i) (e j) * SO.matrix T (f i) (f j) := by
  have he : single i j = false := by rw [single,flip_away hij.ne.symm];rfl
  rw [pair,row h he,col h he,phi_col,single,Direct.phi_flip _ _ (show base n i = false from rfl)]
  rfl

/-- The empty-subset diagonal of the square includes exactly the scalar
of Spin.quadratic. No choice of based group or Lie algebra basis enters. -/
theorem square (h : Tangent X T) :
    (X^2) (base n) (base n) = X (base n) (base n) ^ 2 +
      PhaseTwo.ManuscriptLate.Spin.quadratic (SO.matrix T) (SO.vector T) := by
  rw [sq,Matrix.mul_apply,sum_rows _ (by
    intro y hy
    rw [sparse h y hy,zero_mul])]
  simp only [singleton_term h,PhaseTwo.ManuscriptLate.Spin.quadratic,
    PhaseTwo.ManuscriptLate.Spin.scalar]
  rw [add_assoc,sq,add_comm _ (SO.quad _)]
  congr 1
  apply congrArg (SO.quad (SO.vector T) + ·)
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  split
  · exact pair_term h (by assumption)
  rfl

theorem null_eq (h : Tangent X T) (hz : X^2 = 0) :
    X (base n) (base n) ^ 2 =
      PhaseTwo.ManuscriptLate.Spin.quadratic (SO.matrix T) (SO.vector T) := by
  have he := square h
  rw [hz,Matrix.zero_apply] at he
  rw [← zero_add (X _ _ ^ 2),he,add_right_comm,twice R,zero_add]

#print axioms square
#print axioms null_eq
end Vacuum

end
end PhaseTwo.ManuscriptLate.SpinComparison.Clifford
