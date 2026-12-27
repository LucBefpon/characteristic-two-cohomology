import CharTwo.SymbolBiOrderCoaction
import CharTwo.FamilyExtended

/-! # The coaction fixes the Rees parameter over every ground field -/

noncomputable section
namespace CharTwo.Increasing
open AffineGroup
open scoped TensorProduct
set_option autoImplicit false
variable {K A B : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
  {G : AffineGroup K A} (J : Increasing K B) {X : G.AlgebraAction B}
  (h : J.toIndexedAlgebra.ComponentStable X)

theorem parameter_coaction :
    h.action.ρ J.parameter = J.parameter ⊗ₜ[K] (1 : A) := by
  let E := J.toIndexedAlgebra
  obtain ⟨p,hp⟩ := (E.incl 1).exists_extend
  let x : E.space 1 := ⟨1,J.mono zero_le_one J.one⟩
  have hx : p 1 = J.parameter := LinearMap.congr_fun hp x
  change h.coaction (E.incl 1 x) = _
  unfold IndexedAlgebra.ComponentStable.coaction
  erw [IndexedAlgebra.lift_incl,h.component_extend 1 p hp x]
  change TensorProduct.map p LinearMap.id (X.ρ 1) = _
  rw [map_one,Algebra.TensorProduct.one_def,TensorProduct.map_tmul,hx]
  rfl

theorem polynomial_coaction (p : Polynomial K) :
    h.action.ρ (algebraMap (Polynomial K) J.rees p) =
      (algebraMap (Polynomial K) J.rees p) ⊗ₜ[K] (1 : A) := by
  let f : J.rees →ₐ[K] J.rees ⊗[K] A := Algebra.TensorProduct.includeLeft
  change _ = f (algebraMap (Polynomial K) J.rees p)
  rw [J.scalar_polynomial,← Polynomial.aeval_algHom_apply,← Polynomial.aeval_algHom_apply,
    J.parameter_coaction h]
  rfl

theorem polynomial_action (u : G.Dual) (x : J.rees) (p : Polynomial K) :
    h.action.rep.action u (p • x) = p • h.action.rep.action u x := by
  rw [Algebra.smul_def,Algebra.smul_def]
  change Bar.FiniteGroup.slice u.lin (h.action.ρ _) =
    _ * Bar.FiniteGroup.slice u.lin (h.action.ρ x)
  rw [map_mul,J.polynomial_coaction h]
  generalize h.action.ρ x = z
  induction z using TensorProduct.inductionOn with
  | add a b ha hb => rw [mul_add,map_add,ha,hb,map_add,mul_add]
  | tmul y a =>
    rw [Algebra.TensorProduct.tmul_mul_tmul,one_mul,Bar.FiniteGroup.slice_simple,
      Bar.FiniteGroup.slice_simple,mul_smul_comm]

end CharTwo.Increasing
