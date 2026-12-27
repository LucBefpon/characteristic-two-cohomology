import PhaseTwo.ManuscriptChowRelations

/-!
# Comparison with integral cycles modulo rational equivalence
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

variable (F R) [Algebra.FiniteType F R]

theorem prime_comparison : ∃ e : CH3 F R ≃ₗ[ℤ] PrimeChow F R, ∀ I h,
    e (cl F _ I h) = (rational F R).mkQ (fundamental F I h) := by
  obtain ⟨φ,hφ⟩ := forward F R
  let ψ := (rational F R).liftQ _ (rational_le F R)
  let q := (relations F (codimThree F R)).mkQ
  have hl : (ψ.comp φ).comp q = q := by
    apply Finsupp.lhom_ext
    rintro ⟨I,h⟩ n
    have he : ψ (φ (cl F _ I h)) = cl F _ I h := by
      rw [hφ]
      exact prime_cl F I h
    rw [show Finsupp.single (⟨I,h⟩ : {J // (codimThree F R).bound J}) n =
          n • cycle (codimThree F R) I h from by
        rw [cycle,Finsupp.smul_single,smul_eq_mul,mul_one],map_smul,map_smul]
    exact congrArg (n • ·) he
  have hr : (φ.comp ψ).comp (rational F R).mkQ = (rational F R).mkQ := by
    apply Finsupp.lhom_ext
    intro P n
    have he : φ (primeMap F R (Finsupp.single P 1)) = (rational F R).mkQ (Finsupp.single P 1) := by
      rw [primeMap,Finsupp.linearCombination_single,one_smul]
      exact (hφ P.val (Or.inr P.property.2.le)).trans
        (congrArg (rational F R).mkQ (fundamental_prime F P))
    rw [show Finsupp.single P n = n • Finsupp.single P (1 : ℤ) from by
        rw [Finsupp.smul_single,smul_eq_mul,mul_one],map_smul,map_smul]
    exact congrArg (n • ·) he
  refine ⟨LinearEquiv.ofLinearMap φ ψ ?_ ?_,hφ⟩
  · apply LinearMap.ext
    intro x
    obtain ⟨u,rfl⟩ := (rational F R).mkQ_surjective x
    exact LinearMap.congr_fun hr u
  apply LinearMap.ext
  intro x
  obtain ⟨u,rfl⟩ := (relations F (codimThree F R)).mkQ_surjective x
  exact LinearMap.congr_fun hl u

end
end PhaseTwo.ManuscriptChow
