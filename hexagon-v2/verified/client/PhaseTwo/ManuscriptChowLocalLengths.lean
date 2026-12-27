import PhaseTwo.ManuscriptChowLengths
import Mathlib.RingTheory.Length

/-!
# Additivity of generic multiplicities under cutting and taking residuals
-/
namespace PhaseTwo.ManuscriptChow
noncomputable section
open CharTwo CharTwo.ExtensionA204.ChowObstruction
open _root_.PhaseTwo.Parity Module
open scoped Classical TensorProduct Polynomial
set_option autoImplicit false
set_option maxHeartbeats 760000
set_option synthInstance.maxHeartbeats 120000

variable {F R A B : Type} [Field F] [CommRing R] [CommRing A] [CommRing B]

open Algebra Cardinal
open scoped nonZeroDivisors
variable [Algebra F R] [Algebra F A] [Algebra F B]

open scoped ENat
theorem len_split (I : Ideal R) (x : R) :
    Module.length R (R ⧸ I) =
      Module.length R (R ⧸ residual I x) + Module.length R (R ⧸ cut I x) := by
  let q := Ideal.Quotient.mkₐ R I
  let f := Ideal.Quotient.factorₐ R (show I ≤ cut I x from le_sup_left)
  let l := q.toLinearMap.comp (LinearMap.mulLeft R x)
  have hf : Function.Surjective f.toLinearMap := by
    intro y
    obtain ⟨z,rfl⟩ := Ideal.Quotient.mk_surjective y
    exact ⟨q z,rfl⟩
  have he : f.toLinearMap.ker = l.range := by
    ext y
    obtain ⟨z,rfl⟩ := Ideal.Quotient.mk_surjective y
    rw [LinearMap.mem_ker,LinearMap.mem_range]
    change Ideal.Quotient.mk (cut I x) z = 0 ↔ ∃ w, q (x*w) = q z
    rw [Ideal.Quotient.eq_zero_iff_mem,mem_cut_iff]
    apply exists_congr
    intro w
    rw [← Ideal.Quotient.eq_zero_iff_mem,← Ideal.Quotient.mkₐ_eq_mk R,map_sub,sub_eq_zero,eq_comm]
  have hk : (residual I x).restrictScalars R = l.ker := by
    ext y
    rw [LinearMap.mem_ker]
    exact (Ideal.Quotient.eq_zero_iff_mem (I := I) (a := x*y)).symm
  let e : (R ⧸ residual I x) ≃ₗ[R] l.range :=
    (Submodule.quotEquivOfEq _ _ hk).trans l.quotKerEquivRange
  have hd := Module.length_eq_add_of_exact _ f.toLinearMap
    (Submodule.subtype_injective _) hf (LinearMap.exact_subtype_ker_map f.toLinearMap)
  rw [he,← e.length_eq] at hd
  exact hd

theorem loc_residual (S : Submonoid R) (T : Type) [CommRing T] [Algebra R T]
    [IsLocalization S T] (I : Ideal R) (x : R) :
    residual (I.map (algebraMap R T)) (algebraMap R T x) =
      (residual I x).map (algebraMap R T) := by
  ext z
  obtain ⟨r,s,rfl⟩ := IsLocalization.exists_mk'_eq S z
  change algebraMap R T x * IsLocalization.mk' T r s ∈ I.map (algebraMap R T) ↔ _
  rw [IsLocalization.mul_mk'_eq_mk'_of_mul]
  rw [IsLocalization.mk'_mem_map_algebraMap_iff,IsLocalization.mk'_mem_map_algebraMap_iff]
  apply exists_congr
  intro m
  rw [mul_left_comm]
  rfl

end
end PhaseTwo.ManuscriptChow
