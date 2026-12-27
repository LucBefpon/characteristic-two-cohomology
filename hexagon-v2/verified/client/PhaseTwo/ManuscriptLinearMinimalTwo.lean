import PhaseTwo.ManuscriptLinearMinimalSmall

/-! # The irreducible determinant in the size-two GL presentation -/
namespace PhaseTwo.ManuscriptLate.LinearCone.Minimal
noncomputable section
open Finset Minors
open CharTwo.ExtensionA204.ConcreteExamples
open Pf (Wanted)
set_option autoImplicit false
set_option maxHeartbeats 980000

variable {K R S : Type} [Field K] [CommRing R] [CommRing S] {n r : ℕ}
variable [CharP K 2]

open MvPolynomial (X aeval)
variable (K)

theorem size_two :
    RingHom.ker (present K (1 : Fin 2)).toRingHom = Ideal.span {quadratic K} := by
  rw [present_kernel (1 : Fin 2) 1]
  apply le_antisymm
  · apply Ideal.span_le.mpr
    rintro _ ⟨q,hq,rfl⟩
    cases q with
    | coeff s hs ht =>
      have hh : 2*s ≤ 2+1 := (show Wanted 2 s from hq.1).choose_spec.2
      have hd : 2 ≤ s := hq.2
      omega
    | mat i j =>
      rw [reduced_mat]
      exact Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_singleton _))
  apply Ideal.span_le.mpr
  rintro _ rfl
  apply Ideal.subset_span
  refine ⟨.mat 0 0,⟨show ¬((0 : Fin 2) = 1 ∧ (0 : Fin 2) = 1) by decide,le_rfl⟩,?_⟩
  rw [reduced_mat,Matrix.one_apply_eq,mul_one]

omit [CharP K 2] in
theorem quadratic_ne_zero : quadratic K ≠ 0 := by
  let f (i : Var (1 : Fin 2)) : K := if i = a₂ then 1 else 0
  have ha : f a₂ = 1 := ite_eq_left rfl
  have hb : f b₂ = 0 := ite_eq_right (by decide)
  intro h
  have hh := congrArg (aeval f) h
  rw [quadratic,map_add,map_pow,map_mul,MvPolynomial.aeval_X,MvPolynomial.aeval_X,ha,hb,
    one_pow,zero_mul,add_zero,map_zero] at hh
  exact one_ne_zero hh

/-- In size two the general proof of primality also verifies the
printed irreducibility assertion for the single remaining quadric. -/
theorem quadratic_irreducible : Irreducible (quadratic K) := by
  let : IsDomain (AlgebraOf K 2) := (Ideal.Quotient.isDomain_iff_prime _).mpr (prime K 2)
  apply Prime.irreducible
  rw [← Ideal.span_singleton_prime (quadratic_ne_zero K),← size_two]
  exact RingHom.ker_isPrime _

end
end PhaseTwo.ManuscriptLate.LinearCone.Minimal
