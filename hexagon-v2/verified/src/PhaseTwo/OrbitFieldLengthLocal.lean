import PhaseTwo.OrbitFieldLengthJets
import PhaseTwo.MultiplicityKrull

/-! # Actual lengths and local dimensions are unchanged by extension of the residue field -/

namespace PhaseTwo.OrbitFieldLength
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.AlgebraAction
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 820000
variable {K B L C : Type} [Field K] [CommRing B] [Algebra K B]
    [Field L] [Algebra K L] [CommRing C] [Algebra L C]
    {j : B →+* C} (h : Scalar.Extends K L j) (p : B →ₐ[K] K)
open Multiplicity Polynomial
variable [Algebra.FiniteType K B] [Algebra.FiniteType L C]


theorem length_base (n : ℕ) :
    Module.length B (B ⧸ (RingHom.ker p)^n) =
      Module.length C (C ⧸ (RingHom.ker (lift h p))^n) := by
  rw [(point_rational p).length,(point_rational (lift h p)).length,jet_finrank h p]

theorem local_base (n : ℕ) :
    letI : (RingHom.ker p).IsPrime := RingHom.ker_isPrime _
    letI : (RingHom.ker (lift h p)).IsPrime := RingHom.ker_isPrime _
    localLength (RingHom.ker p) n = localLength (RingHom.ker (lift h p)) n := by
  let := RingHom.ker_isMaximal_of_surjective _ (point_surj p)
  let := RingHom.ker_isMaximal_of_surjective _ (point_surj (lift h p))
  rw [localLength_eq,localLength_eq]
  exact length_base h p n

theorem polynomial_base (a : ℚ[X]) :
    letI : (RingHom.ker p).IsPrime := RingHom.ker_isPrime _
    letI : (RingHom.ker (lift h p)).IsPrime := RingHom.ker_isPrime _
    IsLengthPolynomial (RingHom.ker p) a ↔ IsLengthPolynomial (RingHom.ker (lift h p)) a := by
  let := RingHom.ker_isPrime p
  let := RingHom.ker_isPrime (lift h p)
  simp only [IsLengthPolynomial,local_base h p]

theorem dimension_base :
    letI : (RingHom.ker p).IsPrime := RingHom.ker_isPrime _
    letI : (RingHom.ker (lift h p)).IsPrime := RingHom.ker_isPrime _
    ringKrullDim (Localization.AtPrime (RingHom.ker p)) =
      ringKrullDim (Localization.AtPrime (RingHom.ker (lift h p))) := by
  let := RingHom.ker_isMaximal_of_surjective _ (point_surj p)
  let := RingHom.ker_isMaximal_of_surjective _ (point_surj (lift h p))
  obtain ⟨a,ha,_⟩ := (point_rational p).local_polynomial
  exact ((point_rational p).hilbert_samuel ha).1.trans
    ((point_rational (lift h p)).hilbert_samuel ((polynomial_base h p a).mp ha)).1.symm

end
end PhaseTwo.OrbitFieldLength
