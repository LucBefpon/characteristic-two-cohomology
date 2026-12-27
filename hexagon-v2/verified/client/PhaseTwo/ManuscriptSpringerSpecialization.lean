import PhaseTwo.ManuscriptSpringerBased

/-!
# Passing a based curve to the reduced unipotent variety
-/
namespace PhaseTwo.ManuscriptSpringer
noncomputable section
open CharTwo CharTwo.AffineGroup PhaseTwo.ManuscriptPicard.Unipotent
open PhaseTwo.ManuscriptPicard.Unipotent.Depth
open scoped Classical TensorProduct Pointwise
set_option autoImplicit false
set_option maxHeartbeats 820000
set_option synthInstance.maxHeartbeats 150000

variable {K A B C E L : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    [CommRing C] [Algebra K C] [Field E] [Algebra K E] [Field L] [Algebra K L]
    {G : AffineGroup K A} {r p n : ℕ} {χ : Fin r → A} {ι σ : Type}

namespace Descent
open CharTwo.AffineGroup.Point Algebra.TensorProduct Polynomial
open CharTwo.Lattice CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.AffineGroup.Flag.Path PhaseTwo.Manuscript.Forms
open scoped Polynomial
variable {D : IntermediateField K L} {F : (G.extendField L).Flag} {d : F.Data}
    {b : F.P} {y : (G.extendField L).Point L} {P : (G.extendField L).Point L[X]}

theorem geometric_value (p : ℕ) (G : AffineGroup K A) (L : Type) [Field L] [Algebra K L] (a : A) :
    (geometric p G L).eval ((1:L) ⊗ₜ[K] a) = (1:L) ⊗ₜ[K] restrict p G a :=
  G.restrictPoint_symm_one _ _ _ _

theorem geometric_onto (p : ℕ) (G : AffineGroup K A) (L : Type) [Field L] [Algebra K L] :
    Function.Surjective (geometric p G L).eval := by
  intro z
  induction z using TensorProduct.inductionOn with
  | add x y hx hy =>
    obtain ⟨b,rfl⟩ := hx
    obtain ⟨c,rfl⟩ := hy
    exact ⟨_,map_add _ _ _⟩
  | tmul c a =>
    obtain ⟨b,rfl⟩ := Ideal.Quotient.mkₐ_surjective K (ideal p G) a
    exact ⟨c ⊗ₜ[K] b,by rw [Scalar.map_tmul,geometric_value,Scalar.smul_one]⟩

theorem based_curve (D : IntermediateField K L) (hp : Power p P) (h₀ : specializeAt 0 P = 1)
    (hf : ∀ t ∈ D, RationalPoint D (specializeAt t P)) :
    ∃ q, Curve D (identity p G) q ∧ Point.extend q (geometric p G L) = P := by
  let q := Scalar.extend L (toPoint hp.on.restrictField)
  have hq : Point.extend q (geometric p G L) = P := by
    rw [show q = _ from rfl,geometric_extend,point_toPoint,MulEquiv.symm_apply_apply]
  have he (t : L) (a : A) :
      (q ((1:L) ⊗ₜ[K] restrict p G a)).eval t = (specializeAt t P).eval ((1:L) ⊗ₜ[K] a) := by
    rw [← hq,specializeAt_eval,extend_eval,geometric_value]
  refine ⟨q,⟨?_,?_⟩,hq⟩
  · intro z
    induction z using TensorProduct.inductionOn with
    | add a b ha hb => rw [map_add,eval_add,ha,hb,map_add]
    | tmul c z =>
      obtain ⟨a,rfl⟩ := Ideal.Quotient.mkₐ_surjective K (ideal p G) z
      change (q (c ⊗ₜ[K] restrict p G a)).eval 0 = _
      rw [Scalar.map_tmul,eval_smul,he,h₀,Point.one_eval,Algebra.algebraMap_self_apply,
        G.extendField_ε,origin_tmul,← point_eval,point_identity,Point.one_eval,Algebra.algebraMap_self_apply]
      rfl
  intro z t ht
  obtain ⟨a,rfl⟩ := Ideal.Quotient.mkₐ_surjective K (ideal p G) z
  exact (he t a).symm ▸ hf t ht a

end Descent

end
end PhaseTwo.ManuscriptSpringer
