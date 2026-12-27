import PhaseTwo.ManuscriptLinearMinimalGenerators
import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-! # Ordinary polynomial degrees before and after trace elimination -/
namespace PhaseTwo.ManuscriptLate.LinearCone.Minimal
noncomputable section
open Finset Minors
open CharTwo.ExtensionA204.ConcreteExamples
open Pf (Wanted)
set_option autoImplicit false
set_option maxHeartbeats 980000

variable {K R S : Type} [Field K] [CommRing R] [CommRing S] {n r : ℕ}
variable [CharP K 2]

open MvPolynomial

omit [CharP K 2] in
theorem piece_homogeneous (x : Poly n K) (d : ℕ) : (piece d x).IsHomogeneous d := by
  induction x using MvPolynomial.induction_on generalizing d with
  | C c =>
    rw [piece,C_eq_algebraMap,AlgHom.commutes]
    change ((Polynomial.C (C c : Poly n K)).coeff d).IsHomogeneous d
    rw [Polynomial.coeff_C]
    split
    · subst d
      exact isHomogeneous_C _ _
    exact isHomogeneous_zero _ _ d
  | add x y hx hy =>
    rw [piece,map_add,Polynomial.coeff_add]
    exact (hx d).add (hy d)
  | mul_X x i hx =>
    rw [piece,map_mul,stretch_X,← mul_assoc,Polynomial.coeff_mul_C]
    cases d with
    | zero =>
      rw [Polynomial.coeff_mul_X_zero,zero_mul]
      exact isHomogeneous_zero _ _ _
    | succ d =>
      rw [Polynomial.coeff_mul_X]
      exact (hx d).mul (isHomogeneous_X K _)

theorem equation_homogeneous (q : Eqn n) : (equation K q).IsHomogeneous (degree q) := by
  rw [← piece_self q]
  exact piece_homogeneous _ _

omit [CharP K 2] in
theorem substitute_homogeneous (a : Fin n) {p : Poly n K} {d : ℕ} (hp : p.IsHomogeneous d) :
    (substitute K a p).IsHomogeneous d := by
  unfold substitute
  rw [← one_mul d]
  refine hp.aeval _ ?_
  intro i
  split
  · exact isHomogeneous_X K _
  apply IsHomogeneous.sum
  intro j hj
  have hk : pivot j ≠ pivot a := mt pivot_inj.mp (mem_erase.mp hj).1
  rw [keepVar,dite_eq_left hk]
  exact isHomogeneous_X K _

omit [CharP K 2] in
theorem inject_homogeneous (a : Fin n) {p : Free K a} {d : ℕ} (hp : p.IsHomogeneous d) :
    (inject K a p).IsHomogeneous d := by
  unfold inject
  rw [← one_mul d]
  exact hp.aeval _ (fun _ => isHomogeneous_X K _)

theorem reduced_homogeneous (a : Fin n) (q : Eqn n) :
    (reducedEqn K a q).IsHomogeneous (degree q) :=
  substitute_homogeneous a (equation_homogeneous q)

end
end PhaseTwo.ManuscriptLate.LinearCone.Minimal
