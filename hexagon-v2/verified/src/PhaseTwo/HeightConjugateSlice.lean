import PhaseTwo.HeightConjugateScalar

/-! # Slices of geometric adjoint vectors and their torus weights -/

noncomputable section
namespace PhaseTwo.HeightConjugate
open CharTwo CharTwo.AffineGroup CharTwo.Lattice
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {K A : Type} [Field K] [CommRing A] [Algebra K A] {G : AffineGroup K A}
    {r : ℕ} {T : G.Torus r} {F : G.Flag} {d : F.Data}
    {L : Type} [Field L] [Algebra K L]


def slice (p : L →ₗ[K] K) (v : (G.extendField L).lie) : G.lie := by
  let w := p.comp ((v.val.lin.restrictScalars K).comp (Algebra.TensorProduct.includeRight (R := K) (A := L) (B := A)).toLinearMap)
  refine ⟨Dual.ofLin G w,?_⟩
  intro a b
  change p (v.val.lin (Scalar.incl K L A (a*b))) =
    G.ε a * p (v.val.lin (Scalar.incl K L A b)) + G.ε b * p (v.val.lin (Scalar.incl K L A a))
  rw [map_mul,v.property,Scalar.incl_apply,Scalar.incl_apply,G.extendField_ε,G.extendField_ε,
    map_add,← Algebra.smul_def,← Algebra.smul_def,map_smul,map_smul,smul_eq_mul,smul_eq_mul]

theorem slice_eval (p : L →ₗ[K] K) (v : (G.extendField L).lie) (a : A) :
    (slice p v).val.lin a = p (v.val.lin (1 ⊗ₜ[K] a)) := rfl

theorem slice_zero (v : (G.extendField L).lie) (h : ∀ p : L →ₗ[K] K, slice p v = 0) :
    v = 0 := by
  apply Subtype.ext
  apply Dual.ext
  intro a
  change v.val.lin a = 0
  induction a using TensorProduct.inductionOn with
  | add a b ha hb => rw [map_add,ha,hb,add_zero]
  | tmul c a =>
    have he : v.val.lin ((1 : L) ⊗ₜ[K] a) = 0 := by
      apply Representation.dual_ext (K := K)
      intro p
      rw [map_zero,← slice_eval,h]
      rfl
    rw [← Scalar.smul_one,map_smul,he,smul_zero]

theorem slice_ne {v : (G.extendField L).lie} (h : v ≠ 0) :
    ∃ p : L →ₗ[K] K, slice p v ≠ 0 := by
  by_contra! he
  exact h (slice_zero v he)

theorem slice_ad (sep : (G.extendField L).separating) (p : L →ₗ[K] K)
    (v : (G.extendField L).lie) (x : G.Point K) :
    localAd x (slice p v) = slice p (localAd (extendPoint L x) v) := by
  apply Subtype.ext
  apply Dual.ext
  intro a
  rw [localAd,localAd,Hom.tangent_apply,slice_eval,slice_eval,Hom.tangent_apply,
    ← extendPoint_inv,conjugate_extend L sep]

theorem slice_weight [Infinite K] (sep : (G.extendField L).separating)
    {v : (G.extendField L).lie} {a : Lattice r} (hv : (scalar_torus L T).Weight a v)
    (p : L →ₗ[K] K) : T.Weight a (slice p v) := by
  intro t
  rw [slice_ad sep,← extend_chart,hv,extend_character]
  apply Subtype.ext
  apply Dual.ext
  intro z
  rw [slice_eval]
  change p (algebraMap K L (character a t : K) * v.val.lin (1 ⊗ₜ[K] z)) =
    (character a t : K) * p (v.val.lin (1 ⊗ₜ[K] z))
  rw [← Algebra.smul_def,map_smul,smul_eq_mul]

end PhaseTwo.HeightConjugate
end
