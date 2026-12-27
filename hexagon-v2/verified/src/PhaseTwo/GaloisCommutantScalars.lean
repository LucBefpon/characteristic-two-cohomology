import PhaseTwo.GaloisCommutantOperator

/-! # Descent of every compatible scalar family -/
namespace PhaseTwo.GaloisBlock.System
noncomputable section
open CharTwo PhaseTwo.GaloisAction
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 600000
variable {K E R I : Type} [Field K] [Field E] [Algebra K E] [CommRing R] [Algebra K R]
    (s : System K E R I)

def scalar (c : s.coefficients) : Module.End K R :=
  GaloisProjection.ofFixed (s.operator c.val) (s.operator_fixed c)

variable [IsGalois K E]

theorem scalar_base (c : s.coefficients) :
    (s.scalar c).baseChange E = s.operator c.val :=
  GaloisProjection.ofFixed_base _ _

theorem scalar_injective : Function.Injective s.scalar := by
  intro c b h
  apply Subtype.ext
  apply s.operator_injective
  rw [← s.scalar_base,← s.scalar_base,h]

theorem scalar_pr (c : s.coefficients) (i : I) :
    (s.pr i).comp ((s.scalar c).baseChange E) = c.val i • s.pr i := by
  rw [s.scalar_base,s.pr_operator]

def scalarHom : s.coefficients →ₐ[K] Module.End K R where
  toFun := s.scalar
  map_zero' := by
    apply GaloisProjection.base_injective E
    rw [s.scalar_base,LinearMap.baseChange_zero]
    apply s.ext
    intro i
    rw [s.pr_operator,LinearMap.comp_zero]
    exact zero_smul E (s.pr i)
  map_one' := by
    apply GaloisProjection.base_injective E
    rw [s.scalar_base,LinearMap.baseChange_one]
    apply s.ext
    intro i
    rw [s.pr_operator]
    exact one_smul E (s.pr i)
  map_add' c b := by
    apply GaloisProjection.base_injective E
    rw [LinearMap.baseChange_add,s.scalar_base,s.scalar_base,s.scalar_base]
    apply s.ext
    intro i
    rw [LinearMap.comp_add,s.pr_operator,s.pr_operator,s.pr_operator]
    exact add_smul (c.val i) (b.val i) _
  map_mul' c b := by
    apply GaloisProjection.base_injective E
    rw [LinearMap.baseChange_mul,s.scalar_base,s.scalar_base,s.scalar_base]
    apply LinearMap.ext
    intro x
    apply s.separate
    intro i
    rw [mul_apply_eq_comp,s.operator_apply,s.operator_apply,s.operator_apply]
    exact mul_smul (c.val i) (b.val i) _
  commutes' a := by
    apply GaloisProjection.base_injective E
    rw [s.scalar_base,Algebra.algebraMap_eq_smul_one (A := Module.End K R),
      LinearMap.baseChange_smul,LinearMap.baseChange_one]
    apply LinearMap.ext
    intro x
    apply s.separate
    intro i
    rw [s.operator_apply,LinearMap.smul_apply,one_apply_eq_self]
    change algebraMap K E a • s.pr i x = s.pr i (a • x)
    rw [← algebraMap_smul E a x,map_smul]

theorem scalarHom_apply (c : s.coefficients) : s.scalarHom c = s.scalar c := rfl

end
end PhaseTwo.GaloisBlock.System
