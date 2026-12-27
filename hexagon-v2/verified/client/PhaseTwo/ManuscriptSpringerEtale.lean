import PhaseTwo.SeparablePointGroup
import PhaseTwo.IntervalDimension
import PhaseTwo.ManuscriptSpringerOpen

/-!
# Étale parameters over the separable closure in arbitrary positive characteristic
An infinitesimal tensor comparison as in SeparablePointDescent.
-/
namespace PhaseTwo.ManuscriptSpringer
namespace Rational
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.OrbitRank
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 650000
variable {K L A : Type} [Field K] [Field L] [Algebra K L] [CommRing A] [Algebra K A]
open Algebra.TensorProduct

open PhaseTwo.SeparablePoint
variable (p : ℕ) [Fact p.Prime] [CharP K p] [CharP L p] [IsPurelyInseparable K L]
    {B : Subalgebra K L}
include p
theorem tensor_nil (w : L ⊗[K] B) :
    w - algebraMap L (L ⊗[K] B) (Scalar.extend L B.val w) ∈ nilradical (L ⊗[K] B) := by
  let z := Scalar.extend L B.val
  let := z.toRingHom.domain_nontrivial
  let := CharP.of_ringHom_of_ne_zero (algebraMap L (L ⊗[K] B)) p (Fact.out : p.Prime).ne_zero
  induction w using TensorProduct.inductionOn with
  | add a b ha hb =>
    rw [map_add,map_add,add_sub_add_comm]
    exact Ideal.add_mem _ ha hb
  | tmul l b =>
    obtain ⟨n,k,hk⟩ := (IsPurelyInseparable.pow_mem K p (B.val b))
    have hb : b ^ (p ^ n) = algebraMap K B k := by
      apply Subtype.ext
      change B.val (b ^ (p ^ n)) = B.val (algebraMap K B k)
      rw [map_pow,B.val.commutes,hk]
    apply mem_nilradical.mpr
    refine ⟨p ^ n,?_⟩
    rw [sub_pow_char_pow,sub_eq_zero,tmul_pow,hb,← Scalar.smul_one L,tensor_ground,
      Scalar.extend_tmul,Algebra.algebraMap_self_apply,← map_pow,mul_pow,← hk,map_mul,Algebra.smul_def]

theorem tensor_ker [Algebra.FiniteType K B] :
    IsNilpotent (RingHom.ker (Scalar.extend L B.val)) := by
  let := Algebra.FiniteType.isNoetherianRing L (L ⊗[K] B)
  apply CoverField.nil_ideal (IsNoetherian.noetherian _)
  intro w hw
  simpa only [RingHom.mem_ker.mp hw,map_zero,sub_zero] using tensor_nil p w

open MvPolynomial Multiplicity Bar.FiniteGroup
variable [Algebra.FiniteType K A]
theorem descends {x : L ⊗[K] A →ₐ[L] L} {n : ℕ} {v : Fin n → A}
    (hj : JetAt (parameters L v) x) {u : Fin n → K}
    (hu : ∀ i, x (1 ⊗ₜ[K] v i) = algebraMap K L (u i)) (a : A) :
    ∃ k : K, algebraMap K L k = x (1 ⊗ₜ[K] a) := by
  let y := Scalar.restrict L x
  let B := y.range
  let q : A →ₐ[K] B := y.rangeRestrict
  let D := L ⊗[K] B
  let z : D →ₐ[L] L := Scalar.extend L B.val
  let b : L ⊗[K] A →ₐ[L] D := Algebra.TensorProduct.map (AlgHom.id L L) q
  let c := (Algebra.ofId L D).comp x
  let f := parameters (K := K) L v
  have hb (w : A) : b (1 ⊗ₜ[K] w) = 1 ⊗ₜ[K] q w := map_tmul _ _ _ _
  have hc (w : A) : c (1 ⊗ₜ[K] w) = algebraMap L D (y w) := rfl
  have hzb : z.comp b = x := by
    apply Scalar.ext L
    intro w
    rw [AlgHom.comp_apply,hb]
    exact Scalar.extend_one L B.val _
  have hzc : z.comp c = x := AlgHom.ext fun w => z.commutes (x w)
  have he : b.comp f = c.comp f := by
    apply MvPolynomial.algHom_ext
    intro i
    have hv : q (v i) = algebraMap K B (u i) := Subtype.ext (hu i)
    rw [AlgHom.comp_apply,AlgHom.comp_apply,
      show f (X i) = 1 ⊗ₜ[K] v i from aeval_X _ _,hb,hc,hv,tensor_ground]
    exact congrArg (algebraMap L D) (hu i).symm
  let : Algebra.FiniteType K B := Algebra.FiniteType.of_surjective q y.rangeRestrict_surjective
  have hz : IsNilpotent (RingHom.ker z) := tensor_ker (B := B) p
  have hh : b = c := (hj D z hz (c.comp f) (by rw [← AlgHom.comp_assoc,hzc])).unique
    ⟨hzb,he⟩ ⟨hzc,rfl⟩
  obtain ⟨l,hl⟩ := Module.Projective.exists_dual_eq_one K (one_ne_zero : (1 : B) ≠ 0)
  have hw := DFunLike.congr_fun hh ((1 : L) ⊗ₜ[K] a)
  rw [hb,hc] at hw
  change (1 : L) ⊗ₜ[K] q a = (y a) ⊗ₜ[K] (1 : B) at hw
  have e := congrArg (Bar.FiniteGroup.slice l) hw
  rw [slice_simple,slice_simple,hl,one_smul,Algebra.smul_def,mul_one] at e
  exact ⟨_,e⟩

end
end Rational
end PhaseTwo.ManuscriptSpringer
