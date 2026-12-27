import PhaseTwo.ManuscriptLateSpGroupReduced
import CharTwo.VertexMatrixConeLie
import CharTwo.GroupReconstruction

/-! # Theorem 12.6, symplectic tangent matrices on all test rings

Differentiate the form equation over dual numbers. The calculation
also detects the restricted square through the matrix coefficients
in the original affine group.
-/
namespace PhaseTwo.ManuscriptLate.Sp
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Representation
open CharTwo.ExtensionA204.ConcreteExamples
open Minors (Letter)
set_option autoImplicit false
set_option maxHeartbeats 950000
variable {K R S : Type} [Field K] [CommRing R] [CommRing S] {n : ℕ}
open CharTwo.Symbol.Jets CharTwo.AffineGroup.DualTest
open scoped TensorProduct
variable [Algebra K R]

def tangent (v : Coord K n →ₗ[K] R) : M n R := Matrix.of fun i j => v (entry K n i j)

theorem tangent_conv (u v : Coord K n →ₗ[K] R) :
    tangent ((group K n).conv u v) = tangent u * tangent v := by
  ext i j
  have hΔ : (group K n).Δ (entry K n i j) =
      ∑ k, entry K n i k ⊗ₜ[K] entry K n k j := by
    rw [← universal_product,entry_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    change (entry K n i k ⊗ₜ[K] (1 : Coord K n)) * ((1 : Coord K n) ⊗ₜ[K] entry K n k j) = _
    rw [Algebra.TensorProduct.tmul_mul_tmul,mul_one,one_mul]
  simp only [tangent,Matrix.of_apply,conv_apply,hΔ,map_sum,pair_tmul,Matrix.mul_apply]

theorem tangent_dual {v : Coord K n →ₗ[K] R} (h : DerivesAt (1 : (group K n).Point R) v) :
    (points K n (Trunc R 2) (DualTest.point h)).val = identityPlus (tangent v) := by
  ext i j
  rw [points_entry,identityPlus_apply (K := K)]
  change cut K 2 ((DualTest.direction h).first (entry K n i j)) = _
  rw [Symbol.Direction.first,entry_one]
  simp only [Matrix.one_apply,apply_ite (algebraMap K R),map_zero,map_one]
  rfl

theorem tangent_ext {v w : Coord K n →ₗ[K] R} (hv : DerivesAt (1 : (group K n).Point R) v)
    (hw : DerivesAt (1 : (group K n).Point R) w) (he : tangent v = tangent w) : v = w := by
  have h : DualTest.point hv = DualTest.point hw := by
    apply (points K n _).injective
    apply Subtype.ext
    rw [tangent_dual,tangent_dual,he]
  rw [← point_slope hv,← point_slope hw,h]

omit [Algebra K R] in
private theorem conjugate (X : M n R) :
    sympJ (Trunc R 2) n * identityPlus X * sympJ (Trunc R 2) n =
      identityPlus (sympJ R n * X * sympJ R n) := by
  let u : M n R →+* M n (Trunc R 2) := (algebraMap R (Trunc R 2)).mapMatrix
  have h : u (sympJ R n) = sympJ (Trunc R 2) n := transport _ _
  simp only [identityPlus,mul_add,mul_one,add_mul,square]
  change 1 + sympJ (Trunc R 2) n * (epsilon R • u X) * sympJ (Trunc R 2) n =
    1 + epsilon R • u (sympJ R n * X * sympJ R n)
  rw [map_mul,map_mul,h,add_right_inj]
  ext i j
  simp only [Matrix.mul_apply,Matrix.smul_apply,smul_eq_mul,Finset.sum_mul,Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  ring

variable [CharP K 2]
theorem dual_form (K : Type) [Field K] [CharP K 2] [Algebra K R] (X : M n R) :
    (identityPlus X).transpose * sympJ (Trunc R 2) n * identityPlus X = sympJ (Trunc R 2) n ↔
      X.transpose * sympJ R n = sympJ R n * X := by
  let J := sympJ (Trunc R 2) n
  let Y := identityPlus X
  have hY : Y * Y = 1 := by rw [identityPlus_mul,twice K,identityPlus_zero]
  have ht : Y.transpose = identityPlus X.transpose := by
    unfold Y
    rw [identityPlus,Matrix.transpose_add,Matrix.transpose_one,Matrix.transpose_smul]
    rfl
  have hh : Y.transpose * J * Y = J ↔ Y.transpose = J * Y * J := by
    constructor
    · intro h
      calc
        _ = Y.transpose * J * Y * Y * J := by rw [mul_assoc (Y.transpose * J),hY,mul_one,mul_assoc,square,mul_one]
        _ = _ := by rw [h]
    intro h
    rw [h,mul_assoc (J*Y),square,mul_one,mul_assoc,hY,mul_one]
  rw [hh,ht,conjugate]
  constructor
  · intro h
    have hu := congrArg (fun m : M n (Trunc R 2) => m.map (DualTest.slope K R)) h
    simp only [slope_identityPlus] at hu
    rw [hu,mul_assoc,square,mul_one]
  intro h
  rw [← h,mul_assoc,square,mul_one]
end
end PhaseTwo.ManuscriptLate.Sp
