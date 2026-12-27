import PhaseTwo.ManuscriptOrbitDoubleHeight

/-!
# Inverting the positive height parameter

Exhaustiveness puts every Laurent polynomial in the localization of
the height Rees ring. A field fiber with nonzero parameter therefore
receives the entire coefficient algebra.
-/

noncomputable section
namespace PhaseTwo.ManuscriptOrbit.Double

open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Vertex CharTwo.Vertex.FRegular CharTwo.FamilyFields
open CharTwo.Extension.TangentAndRees CharTwo.Extension.ConstantRees
open CharTwo.Extension.FaceData CharTwo.Extension.FaceCartan CharTwo.Extension.OrbitGeometry
open CharTwo.AstraSprint.Orbit CharTwo.AstraSprint.Lines
open _root_.PhaseTwo.Orbit _root_.PhaseTwo.Clauses
open scoped Classical TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 180000

variable {K L R S : Type} [Field K] [Field L] [Algebra K L] [CommRing R] [Algebra K R]
    [CommRing S] [Algebra K S]

open AddMonoidAlgebra Algebra.TensorProduct

variable (W : Increasing K R)

theorem clear (x : LaurentPolynomial R) :
    ∃ (n : ℕ) (a : W.rees), x * W.parameter.val ^ n = a.val := by
  induction x using AddMonoidAlgebra.induction_linear with
  | zero => exact ⟨0,0,zero_mul _⟩
  | add x y hx hy =>
    obtain ⟨m,a,ha⟩ := hx
    obtain ⟨n,b,hb⟩ := hy
    refine ⟨m+n,a*W.parameter^n + b*W.parameter^m,?_⟩
    change (x+y)*_ = a.val*W.parameter.val^n + b.val*W.parameter.val^m
    rw [add_mul,pow_add,← mul_assoc,ha,mul_comm (W.parameter.val^m),← mul_assoc,hb]
  | single i a =>
    obtain ⟨k,hk⟩ := W.exhaustive a
    let n := (k-i).toNat
    have hn : a ∈ W.space (i+n) := W.mono (by dsimp [n]; omega) hk
    refine ⟨n,W.toIndexedAlgebra.incl (i+n) ⟨a,hn⟩,?_⟩
    change single i a * single 1 (1 : R) ^ n = single (i+(n : ℤ)) a
    rw [single_pow,one_pow,single_mul_single,mul_one,nsmul_eq_mul,mul_one]

theorem away : IsLocalization.Away W.parameter (LaurentPolynomial R) := by
  apply IsLocalization.Away.mk
  · apply isUnit_iff_exists_inv.mpr
    refine ⟨single (-1) 1,?_⟩
    change single 1 1 * single (-1) 1 = (1 : AddMonoidAlgebra R ℤ)
    rw [single_mul_single,mul_one,add_neg_cancel,← AddMonoidAlgebra.one_def]
  · exact clear W
  · intro x y he
    exact ⟨0,congrArg (fun a => W.parameter^0 * a) (Subtype.ext he)⟩

variable [Algebra (Polynomial K) L] [IsScalarTower K (Polynomial K) L]
    (hz : IsUnit (algebraMap (Polynomial K) L Polynomial.X))

theorem parameter (L : Type) [Field L] [Algebra (Polynomial K) L] :
    (1 : L) ⊗ₜ[Polynomial K] W.parameter = algebraMap L (L ⊗[Polynomial K] W.rees)
      (algebraMap (Polynomial K) L Polynomial.X) := by
  rw [← IsScalarTower.algebraMap_apply,Algebra.TensorProduct.algebraMap_apply',
    W.scalar_polynomial,Polynomial.aeval_X]

omit [Algebra K L] [IsScalarTower K (Polynomial K) L] in
include hz in
theorem unit_parameter :
    IsUnit ((includeRight : W.rees →ₐ[Polynomial K] L ⊗[Polynomial K] W.rees) W.parameter) := by
  rw [includeRight_apply,parameter]
  exact hz.map _

def laurentMap (hz : IsUnit (algebraMap (Polynomial K) L Polynomial.X)) :
    LaurentPolynomial R →+* L ⊗[Polynomial K] W.rees := by
  letI := away W
  exact IsLocalization.Away.lift W.parameter (unit_parameter W hz)

omit [Algebra K L] [IsScalarTower K (Polynomial K) L] in
theorem laurent_apply (x : W.rees) :
    laurentMap W hz x.val = (1 : L) ⊗ₜ[Polynomial K] x := by
  let := away W
  exact IsLocalization.Away.lift_eq W.parameter (unit_parameter W hz) x

def coefficient (hz : IsUnit (algebraMap (Polynomial K) L Polynomial.X)) :
    R →ₐ[K] L ⊗[Polynomial K] W.rees where
  __ := (laurentMap W hz).comp LaurentPolynomial.C
  commutes' c := by
    let j : W.rees →ₐ[Polynomial K] L ⊗[Polynomial K] W.rees := includeRight
    exact (laurent_apply W hz (algebraMap K W.rees c)).trans ((j.restrictScalars K).commutes c)

def fromCoeff (hz : IsUnit (algebraMap (Polynomial K) L Polynomial.X)) :
    L ⊗[K] R →ₐ[L] L ⊗[Polynomial K] W.rees :=
  Algebra.TensorProduct.lift (Algebra.ofId L _) (coefficient W hz)
    (fun _ _ => Algebra.commutes _ _)

theorem fromCoeff_tmul (l : L) (a : R) :
    fromCoeff W hz (l ⊗ₜ[K] a) = algebraMap L (L ⊗[Polynomial K] W.rees) l *
      laurentMap W hz (LaurentPolynomial.C a) := rfl

end PhaseTwo.ManuscriptOrbit.Double
