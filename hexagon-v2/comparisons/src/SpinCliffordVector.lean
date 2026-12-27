import SpinCliffordComparison
import SpinCliffordAxes

/-!
# Clifford Spin represents the B and D sources, including the spin-axis kernel
-/
namespace PhaseTwo.ManuscriptLate.SpinComparison.Clifford
noncomputable section
open SO (Space Index End form Tail)
open Minors (Letter e f)
set_option autoImplicit false
set_option maxHeartbeats 960000
set_option synthInstance.maxHeartbeats 140000
open CharTwo CharTwo.AffineGroup
variable {n : ℕ} {alt : Bool} {K A R S : Type} [Field K] [CommRing A] [Algebra K A]
    [CommRing R] [Algebra K R] [CommRing S] [Algebra K S]
    {G : AffineGroup K A}

variable [CharP K 2]

variable [IsAlgClosed K] [Algebra.FiniteType K A]
    {F : G.Flag} {d : F.Data} (M : Orthogonal.Vector d n alt)

theorem vector_clifford : Nonempty (Identification (vectorAxis M)) :=
  identify (split_vector M) (vectorAxis M) (by have := M.c.size; omega) (vector_cover M).simply

theorem vector_action (e : Identification (vectorAxis M)) (x : G.Point R) (v : Space n alt R) :
    (e.equiv R x).val * ι v * reversal (e.equiv R x).val = ι ((M.vectorHom x).mulVec v) := by
  have hv : toMatrix ((projection M.red M.family).point x) = M.vectorHom x := vector_matrix M x
  rw [e.action,hv]

theorem axis_scalar (e : Identification (vectorAxis M)) (u : Rˣ) (hu : u^2 = 1) :
    (e.equiv R (M.spinAxis u)).val = algebraMap R (algebra n alt R) u.val := by
  have hv : u.val ^ 2 = 1 := by rw [← Units.val_pow_eq_pow_val,hu,Units.val_one]
  have h : (vectorAxis M).point u.val hv = M.spinAxis u :=
    congrArg M.spinAxis (show asUnit u.val hv = u from Units.ext rfl)
  rw [← h,e.scalar]

#print axioms vector_clifford
#print axioms vector_action
#print axioms axis_scalar
#print axioms Identification.fppf_lift

end
end PhaseTwo.ManuscriptLate.SpinComparison.Clifford
