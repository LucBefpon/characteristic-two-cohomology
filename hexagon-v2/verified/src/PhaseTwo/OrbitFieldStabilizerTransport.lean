import PhaseTwo.OrbitFieldStabilizerIso

/-! # Compatibility of marked Lie points and involutions in towers -/
namespace PhaseTwo.OrbitFieldStabilizer
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.AlgebraAction
open CharTwo.AstraSprint.Lines CharTwo.Extension.Integration CharTwo.Extension.OrbitGeometry
open HeightConjugate LineField KernelField Module
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 900000
variable {K A : Type} [Field K] [CommRing A] [Algebra K A] {G : AffineGroup K A}
variable (E L : Type) [Field E] [Algebra K E] [Field L] [Algebra K L] [Algebra E L]
    [IsScalarTower K E L]

theorem tower_group (x : G.Point K) :
    (G.towerIso E L).hom.point (extendPoint L x) = extendPoint L (extendPoint E x) := by
  apply ((G.extendField E).restrictPoint L L).injective
  apply (G.restrictPoint E L).injective
  rw [G.towerIso_point,extendPoint_eq,extendPoint_eq]
  apply Point.ext
  apply AlgHom.ext
  intro a
  change algebraMap K L (x.eval a) = algebraMap E L ((extendPoint E x).eval (1 ⊗ₜ[K] a))
  rw [← G.restrictPoint_eval,extendPoint_eq,IsScalarTower.algebraMap_apply K E L]
  rfl

variable [CharP K 2] [CharP E 2] [Algebra.FiniteType K A] (red : G.Reductive)

theorem tower_vector (v : G.lie) :
    (G.towerIso E L).hom.tangent (KernelField.vector L v) =
      KernelField.vector L (KernelField.vector E v) := by
  apply vector_ext
  intro b
  rw [Hom.tangent_apply,vector_eval]
  induction b using TensorProduct.inductionOn with
  | add b c hb hc => rw [TensorProduct.tmul_add,map_add,map_add,map_add,map_add,hb,hc]
  | tmul c a =>
    rw [G.towerIso_pull,Algebra.smul_def,mul_one,
      ← Scalar.smul_one,map_smul,← Scalar.smul_one (c := c),map_smul,vector_eval,vector_eval,
      smul_eq_mul,smul_eq_mul,map_mul,← IsScalarTower.algebraMap_apply K E L]

variable [CharP L 2]

theorem tower_null (p : Null G) :
    (G.towerIso E L).hom.tangent (extendNull red L p).val =
      (extendNull (red.extendField E) L (extendNull red E p)).val := by
  rw [vector_null,vector_null,vector_null,tower_vector]

end
end PhaseTwo.OrbitFieldStabilizer
