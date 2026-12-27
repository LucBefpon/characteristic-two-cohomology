import CharTwo.CupAction
import CharTwo.SymbolNaturality

/-! # The constant and linear jets under rational conjugation -/
namespace CharTwo.AffineGroup
open scoped TensorProduct
open Algebra.TensorProduct
open Symbol
noncomputable section
set_option autoImplicit false
variable {K A B C : Type} [Field K] [CommRing A] [Algebra K A]
  [CommRing B] [Algebra K B] [CommRing C] [Algebra K C] (G : AffineGroup K A)

theorem conjugation_residue (u : G.Dual) (a : A) :
    G.ε (G.conjugation.rep.action u a) = G.ε a * u.lin 1 := by
  have h (t : A ⊗[K] A) :
      G.ε (Bar.FiniteGroup.slice u.lin t) =
      u.lin (productMap (1 : G.Point A).eval G.generic.eval t) := by
    induction t using TensorProduct.inductionOn with
    | add s t hs ht => simp only [map_add, hs, ht]
    | tmul x y =>
      rw [Bar.FiniteGroup.slice_simple, productMap_apply_tmul, Point.one_eval, ← Algebra.smul_def,
        map_smul, map_smul, smul_eq_mul, smul_eq_mul, mul_comm]
      rfl
  change G.ε (Bar.FiniteGroup.slice u.lin (G.conjugation.ρ a)) = _
  rw [h, ← AlgebraAction.point_def, conjugation_point]
  change u.lin ((G.generic⁻¹ * 1 * G.generic).eval a) = _
  rw [mul_one, inv_mul_cancel, Point.one_eval, Algebra.algebraMap_eq_smul_one, map_smul, smul_eq_mul]

theorem conjugation_mem (u : G.Dual) {a : A} (h : a ∈ G.m) :
    G.conjugation.rep.action u a ∈ G.m := by
  rw [mem_m, conjugation_residue, (G.mem_m a).mp h, zero_mul]

/-- Tensor extension of a linear operation commutes with scalars in the
parameter algebra, without a multiplicativity hypothesis. -/
theorem rTensor_scalar (f : B →ₗ[K] C) (t : B ⊗[K] A) (a : A) :
    f.rTensor A (t * ((1 : B) ⊗ₜ[K] a)) = f.rTensor A t * ((1 : C) ⊗ₜ[K] a) := by
  induction t using TensorProduct.inductionOn with
  | add t r ht hr => rw [add_mul, map_add, ht, hr, map_add, add_mul]
  | tmul x y => rw [tmul_mul_tmul, LinearMap.rTensor_tmul, LinearMap.rTensor_tmul,
      tmul_mul_tmul, mul_one, mul_one]

theorem rTensor_adj (f : B →ₗ[K] C) (v : A →ₗ[K] B ⊗[K] A) :
    (f.rTensor A).comp (G.adj (G.input B) v) =
      G.adj (G.input C) ((f.rTensor A).comp v) := by
  have hl : (f.rTensor A).comp (G.conv (G.input B)⁻¹.eval.toLinearMap v) =
      G.conv (G.input C)⁻¹.eval.toLinearMap ((f.rTensor A).comp v) := by
    apply LinearMap.ext
    intro a
    rw [LinearMap.comp_apply, conv_apply, conv_apply]
    generalize G.Δ a = t
    induction t using TensorProduct.inductionOn with
    | add s t hs ht => simp only [map_add, hs, ht]
    | tmul x y =>
      rw [pair_tmul, pair_tmul, mul_comm, mul_comm ((G.input C)⁻¹.eval.toLinearMap x)]
      exact rTensor_scalar f (v y) (G.σ x)
  rw [adj, adj, ← hl]
  apply LinearMap.ext
  intro a
  rw [LinearMap.comp_apply, conv_apply, conv_apply]
  generalize G.Δ a = t
  induction t using TensorProduct.inductionOn with
  | add s t hs ht => simp only [map_add, hs, ht]
  | tmul x y =>
    rw [pair_tmul, pair_tmul]
    exact rTensor_scalar f _ y

variable [CharP K 2] [Algebra.FiniteType K A]

theorem jet_coaction (a : A) :
    G.linearJet.rTensor A (G.conjugation.ρ a) = G.adjoint.ρ (G.linearJet a) := by
  have h : G.conjugation.ρ.toLinearMap =
      G.adj (G.input A) (G.leftPoint (AlgHom.id K A)).eval.toLinearMap := by
    unfold conjugation conjugationMap
    rw [Point.mul_lin, Point.mul_lin]
    rfl
  have he : (G.linearJet.rTensor A).comp (G.leftPoint (AlgHom.id K A)).eval.toLinearMap =
      G.vector includeLeft := LinearMap.ext fun x => LinearMap.rTensor_tmul _ _ _ _
  change ((G.linearJet.rTensor A).comp G.conjugation.ρ.toLinearMap) a = G.vector G.adjCoact a
  rw [h, rTensor_adj, he, adjCoact_vector]

theorem jet_action (u : G.Dual) (a : A) :
    G.linearJet (G.conjugation.rep.action u a) = G.adjoint.rep.action u (G.linearJet a) := by
  change G.linearJet (Bar.FiniteGroup.slice u.lin (G.conjugation.ρ a)) =
    Bar.FiniteGroup.slice u.lin (G.adjoint.ρ (G.linearJet a))
  rw [← jet_coaction]
  exact (Bar.FiniteGroup.slice_map _ _ _).symm

end
end CharTwo.AffineGroup
