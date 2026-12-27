import PhaseTwo.HeightGradedQuotient
import CharTwo.VertexOrbitRankTangent

/-! # Transport of tangent conditions and retraction of derivatives -/
namespace PhaseTwo.OrbitField
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.AlgebraAction
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 840000
open CharTwo.AffineGroup.OrbitRank
variable {K L B C D E : Type} [Field K] [Field L] [Algebra K L]
    [CommRing B] [Algebra K B] [CommRing C] [Algebra L C]
    [CommRing D] [Algebra K D] [CommRing E] [Algebra L E]
    {i : B →+* C} {j : D →+* E} (h : Scalar.Extends K L i) (k : Scalar.Extends K L j)
    {p : B →ₐ[K] K} {q : C →ₐ[L] L} (hp : ∀ b, q (i b) = algebraMap K L (p b))

include h k in
theorem scalar_annihilator (P : B →ₗ[K] D) (Q : C →ₗ[L] E) (he : ∀ a, Q (i a) = j (P a))
    (v : Module.Dual K B) (w : Module.Dual L C)
    (hw : ∀ a, w (i a) = algebraMap K L (v a)) :
    (∀ a, P a = 0 → v a = 0) ↔ ∀ c, Q c = 0 → w c = 0 := by
  constructor
  · intro hv c hc
    obtain ⟨s,hs⟩ := h.expand c
    rw [← hs,map_sum]
    apply Finset.sum_eq_zero
    intro a _
    rw [map_smul,hw,hv _ (by rw [HeightGraded.part_linear h k P Q he,hc,map_zero]),
      map_zero,smul_zero]
  intro hw' b hb
  apply (algebraMap K L).injective
  rw [← hw,hw' _ (by rw [he,hb,map_zero]),map_zero]

include h hp in
theorem descend_tangent (w : tangentSpace q) (u : L →ₗ[K] K) :
    ∃ v : tangentSpace p, ∀ b, v.val b = u (w.val (i b)) := by
  let v : B →ₗ[K] K := {
    toFun := fun b => u (w.val (i b))
    map_add' := fun a b => by rw [map_add,map_add,map_add]
    map_smul' := fun a b => by
      rw [Algebra.smul_def,map_mul,h.scalar,← Algebra.smul_def,map_smul,smul_eq_mul,
        ← Algebra.smul_def,map_smul]
      rfl }
  have hv (b : B) : v b = u (w.val (i b)) := rfl
  refine ⟨⟨v,?_⟩,hv⟩
  intro a b
  rw [hv,hv,hv,map_mul,w.property,hp,hp,map_add,← Algebra.smul_def,← Algebra.smul_def,
    map_smul,map_smul,smul_eq_mul,smul_eq_mul]

end
end PhaseTwo.OrbitField
