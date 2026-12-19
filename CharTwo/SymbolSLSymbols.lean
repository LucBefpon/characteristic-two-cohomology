import CharTwo.SymbolSLCone
import CharTwo.SymbolSLCohomology

/-!
# Identifying both generators and their product in the comparison maps

Every identification here uses the actual self-Ext, the polynomial
cochain model and the evaluation isomorphism of Theorem A.
-/
namespace CharTwo.SL2
noncomputable section
set_option autoImplicit false
open MvPolynomial
variable (K : Type) [Field K] [CharP K 2]

def z (i : Fin 2) : (group K).polyD.cycles :=
  ⟨(group K).linearJet (off K i),off_cycle K i⟩

theorem z_u : (z K 0).val = u K := rfl
theorem z_v : (z K 1).val = v K := rfl

theorem representative (i : Fin 2) : (group K).extComparison (cohomology K (X i)) =
    (group K).polyD.cls (z K i) := by
  refine (cohomology_initial K (isHomogeneous_X K i)).trans ?_
  apply congrArg (group K).polyD.cls
  apply Subtype.ext
  exact (jet_initial K (bc_order K (Local.homogeneous_origin (isHomogeneous_X K i)))).trans
    (congrArg (group K).linearJet (bc_X K i))

theorem cup_representative (i : Fin 2) : (group K).comparison (cup K (X i)) =
    (group K).polyD.cls (z K i) := representative K i

theorem cup_product : (group K).comparison (cup K (X 0) * cup K (X 1)) =
    (group K).polyD.cls (z K 0 * z K 1) := by
  rw [map_mul,cup_representative,cup_representative,map_mul]

theorem generator_value (i : Fin 2) :
    ((reductive K).maps.cup (cohomology K (X i))).val =
      (group K).polyD.restrict (z K i).val := by
  have e := (AlgEquiv.eq_symm_apply _).mpr (representative K i)
  rw [e]
  exact (reductive K).maps.cycle _

theorem product_value :
    ((reductive K).maps.cup (cohomology K (X 0) * cohomology K (X 1))).val =
      (group K).polyD.restrict (h K)^2 := by
  rw [map_mul]
  exact (congrArg₂ (· * ·) (generator_value K 0) (generator_value K 1)).trans (square_on_cone K)

theorem generator_value_not_square (i : Fin 2) :
    ¬ ∃ y : (group K).Cone,
      y^2 = ((reductive K).maps.cup (cohomology K (X i))).val := by
  rw [generator_value]
  fin_cases i
  · exact (factors_not_square K).1
  · exact (factors_not_square K).2

theorem product_nonzero :
    cohomology K (X 0) * cohomology K (X 1) ≠ 0 := by
  rw [← map_mul]
  exact (cohomology K).map_ne_zero_iff.mpr (mul_ne_zero (X_ne_zero _) (X_ne_zero _))

end
end CharTwo.SL2
