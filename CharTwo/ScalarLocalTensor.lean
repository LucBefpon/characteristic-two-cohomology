import CharTwo.ScalarFactors
import Mathlib.FieldTheory.Normal.Basic
import Mathlib.RingTheory.KrullDimension.Zero
import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
import Mathlib.RingTheory.LocalProperties.Basic

/-!
# Two embeddings of a normal algebraic extension into a local ring

The tensor square of an algebraic extension is zero-dimensional.
On each localization at a maximal ideal, the two embeddings differ
on the residue field by a field automorphism, by normality. The
remaining difference is nilpotent in that localization.
-/
namespace CharTwo.Scalar
open Algebra.TensorProduct
open scoped TensorProduct
noncomputable section
set_option autoImplicit false

variable {K L C : Type} [Field K] [Field L] [Algebra K L] [Normal K L]
    [CommRing C] [Algebra K C]

theorem tensor_dim_zero (K L : Type) [Field K] [Field L] [Algebra K L] [Normal K L] :
    Ring.KrullDimLE 0 (L ⊗[K] L) := by
  refine .mk₀ fun I hI => Ideal.isMaximal_of_isIntegral_of_isMaximal_under (R := L) I ?_
  exact Ideal.isMaximal_iff_isPrime.mpr inferInstance

theorem local_tensor_dim_zero (P : Ideal (L ⊗[K] L)) [P.IsMaximal] :
    Ring.KrullDimLE 0 (Localization.AtPrime P) := by
  let := tensor_dim_zero K L
  exact .of_isLocalization P (Ideal.mem_minimalPrimes_iff_isPrime.mpr inferInstance) _

theorem nearby_twist {R : Type} [CommRing R] [Algebra L R] [Algebra K R] [IsScalarTower K L R]
    [IsLocalRing R] [Ring.KrullDimLE 0 R] (g : L →ₐ[K] R) :
    ∃ σ : L ≃ₐ[K] L, ∀ c, g c - algebraMap L R (σ c) ∈ nilradical R := by
  let m := IsLocalRing.maximalIdeal R
  let : Field (R ⧸ m) := Ideal.Quotient.field _
  let q := Ideal.Quotient.mkₐ K m
  let r := q.comp g
  refine ⟨r.restrictNormal' L,fun c => ?_⟩
  rw [Ring.KrullDimLE.nilradical_eq_maximalIdeal]
  apply Ideal.Quotient.eq.mp
  exact (r.restrictNormal_commutes L c).symm

variable (p : C →ₐ[K] L)
    (hf : ∀ (R : Type) [CommRing R] [Nontrivial R] [Algebra L R] [Algebra K R]
      [IsScalarTower K L R] (g : L →ₐ[K] R),
      (∀ c, g c - algebraMap L R c ∈ nilradical R) → Factors g p)

include hf in
theorem kill_local {R : Type} [CommRing R] [Algebra L R] [Algebra K R] [IsScalarTower K L R]
    [IsLocalRing R] [Ring.KrullDimLE 0 R] (g : L →ₐ[K] R)
    {z : L ⊗[K] C} (hz : IsNilpotent z) :
    productMap (IsScalarTower.toAlgHom K L R) (g.comp p) z = 0 := by
  obtain ⟨σ,hσ⟩ := nearby_twist g
  let f := IsScalarTower.toAlgHom K L R
  let t := f.comp σ.toAlgHom
  let : Algebra L R := t.toRingHom.toAlgebra
  let : IsScalarTower K L R := IsScalarTower.of_algebraMap_eq fun c => (t.commutes c).symm
  refine (hf R g hσ).kill f σ.symm ?_ hz
  intro c
  change f (σ (σ.symm c)) = f c
  rw [AlgEquiv.apply_symm_apply]

include hf in
theorem kill_tensor {z : L ⊗[K] C} (hz : IsNilpotent z) :
    Algebra.TensorProduct.map (AlgHom.id L L) p z = 0 := by
  apply eq_zero_of_localization
  intro P hP
  let R := Localization.AtPrime P
  let := local_tensor_dim_zero P
  let f := IsScalarTower.toAlgHom K L R
  let r := IsScalarTower.toAlgHom K (L ⊗[K] L) R
  let g := r.comp includeRight
  have he (x : L ⊗[K] C) :
      r (Algebra.TensorProduct.map (AlgHom.id L L) p x) = productMap f (g.comp p) x := by
    induction x using TensorProduct.inductionOn with
    | add x y hx hy => rw [map_add,map_add,map_add,hx,hy]
    | tmul c x =>
      rw [Algebra.TensorProduct.map_tmul,productMap_apply_tmul]
      change r (c ⊗ₜ[K] p x) = algebraMap L R c * r ((1 : L) ⊗ₜ[K] p x)
      rw [IsScalarTower.algebraMap_apply L (L ⊗[K] L) R]
      change _ = r (c ⊗ₜ[K] (1 : L)) * _
      rw [← map_mul,tmul_mul_tmul,mul_one,one_mul]
  exact (he z).trans (kill_local p hf g hz)

end
end CharTwo.Scalar
