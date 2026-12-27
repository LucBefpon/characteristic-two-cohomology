import ProjBridgeEquations

/-! Homogeneous prime ideals from evaluations. For any domain, including
the coordinate ring of a nonclosed point, we evaluate in a polynomial
ring with a fresh grading variable. -/
noncomputable section
namespace ProjBridge
open MvPolynomial
attribute [local instance] MvPolynomial.gradedAlgebra
set_option autoImplicit false
set_option maxHeartbeats 650000

variable {K B ι : Type} [Field K] [CommRing B] [Algebra K B]

namespace Cone

def evaluate (K : Type) [Field K] [Algebra K B] (v : ι → B) :
    MvPolynomial ι K →ₐ[K] Polynomial B :=
  aeval (fun j => Polynomial.C (v j) * Polynomial.X)

variable (v : ι → B)

theorem homogeneous_eval {n : ℕ} {f : MvPolynomial ι K} (hf : f.IsHomogeneous n) :
    evaluate K v f = Polynomial.monomial n (aeval v f) := by
  let C' : B →ₐ[K] Polynomial B := Polynomial.CAlgHom
  have he : (fun j => Polynomial.C (v j) * Polynomial.X) =
      (Polynomial.X : Polynomial B) • (fun j => C' (v j)) := by
    funext j
    exact mul_comm _ _
  have hh : aeval (fun j => C' (v j)) f = Polynomial.C (aeval v f) :=
    (comp_aeval_apply _ C' f).symm
  rw [evaluate,he,eval_scale hf,hh,mul_comm,Polynomial.C_mul_X_pow_eq_monomial]

theorem coefficient (f : MvPolynomial ι K) (n : ℕ) :
    (evaluate K v f).coeff n = aeval v (homogeneousComponent n f) := by
  have hs : evaluate K v f =
      ∑ i ∈ Finset.range (f.totalDegree + 1), evaluate K v (homogeneousComponent i f) := by
    rw [← map_sum,sum_homogeneousComponent]
  rw [hs, ← Polynomial.lcoeff_apply,map_sum]
  simp_rw [Polynomial.lcoeff_apply, homogeneous_eval v (homogeneousComponent_isHomogeneous _ f),
    Polynomial.coeff_monomial_apply]
  by_cases h : n < f.totalDegree + 1
  · simp [h]
  · have ht : f.totalDegree < n := Nat.lt_of_succ_le (Nat.le_of_not_gt h)
    simp [h,homogeneousComponent_eq_zero _ _ ht]

theorem vanishes {n : ℕ} {f : MvPolynomial ι K} (hf : f.IsHomogeneous n) :
    evaluate K v f = 0 ↔ aeval v f = 0 := by
  rw [homogeneous_eval v hf]
  exact Polynomial.monomial_eq_zero_iff _ _

theorem homogeneous :
    (RingHom.ker (evaluate K v)).IsHomogeneous (homogeneousSubmodule ι K) := by
  intro n f hf
  suffices h : evaluate K v (homogeneousComponent n f) = 0 by
    rw [← decomposition.decompose'_apply] at h
    exact h
  rw [vanishes v (homogeneousComponent_isHomogeneous n f),← coefficient]
  rw [show evaluate K v f = 0 from hf,Polynomial.coeff_zero]

def prime (K : Type) [Field K] [Algebra K B] [IsDomain B] (v : ι → B) :
    PrimeSpectrum (MvPolynomial ι K) := ⟨RingHom.ker (evaluate K v),RingHom.ker_isPrime _⟩

theorem prime_mem [IsDomain B] {n : ℕ} {f : MvPolynomial ι K} (hf : f.IsHomogeneous n) :
    f ∈ (prime K v).asIdeal ↔ aeval v f = 0 := vanishes v hf

end Cone

/-- Ordinary homogeneous primes with at least one surviving coordinate,
with the subspace topology of the prime spectrum. -/
abbrev ProjectiveSpace (ι K : Type) [Field K] :=
  {q : PrimeSpectrum (MvPolynomial ι K) //
    q.asIdeal.IsHomogeneous (homogeneousSubmodule ι K) ∧ ∃ i, X i ∉ q.asIdeal}

theorem homogeneous_le {I J : Ideal (MvPolynomial ι K)}
    (hI : I.IsHomogeneous (homogeneousSubmodule ι K))
    (test : ∀ (n : ℕ) (f : MvPolynomial ι K), f.IsHomogeneous n → f ∈ I → f ∈ J) :
    I ≤ J := by
  intro f hf
  rw [← sum_homogeneousComponent f]
  exact Ideal.sum_mem J (fun n _ => test n _ (homogeneousComponent_isHomogeneous _ _)
    ((mem_iff_homogeneousComponent_mem hI f).mp hf n))

end ProjBridge
end
