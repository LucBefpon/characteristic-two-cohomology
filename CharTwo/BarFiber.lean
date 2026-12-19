import CharTwo.BarFiberClosed
import CharTwo.BarFiberGeneric

/-!
# Reduction of all scheme fibers over an algebraically closed affine line
The generic fiber is obtained by inverting the images of nonzero
polynomials. All other fibers are the rational specializations for
the evaluation algebras. The comparison uses the residue fields of
the actual prime ideals.
-/
namespace CharTwo.Family
noncomputable section
open scoped TensorProduct
open Polynomial
set_option autoImplicit false
set_option maxHeartbeats 550000
variable {K R : Type} [Field K] [CommRing R] [Algebra (Polynomial K) R]


def parameterPrime (c : K) : PrimeSpectrum (Polynomial K) :=
  ⟨Ideal.span {X-C c},(Ideal.span_singleton_prime (X_sub_C_ne_zero c)).mpr (prime_X_sub_C c)⟩

theorem parameterPrime_injective (K : Type) [Field K] :
    Function.Injective (parameterPrime (K := K)) := by
  intro c d h
  exact linear_unique (parameterPrime c) rfl (congrArg PrimeSpectrum.asIdeal h)

theorem parameterPrime_ne_generic (c : K) : (parameterPrime c).asIdeal ≠ ⊥ := point_not_zero c

theorem parameterPrime_equiv (R : Type) [CommRing R] [Algebra (Polynomial K) R] (c : K) :
    Nonempty (fiberAt R (parameterPrime c) ≃+* fiberPoint R c) :=
  ⟨closedFiberEquiv (parameterPrime c) c rfl R⟩

variable [IsAlgClosed K]

theorem parameter_cases (P : PrimeSpectrum (Polynomial K)) :
    P.asIdeal = ⊥ ∨ ∃! c : K, P = parameterPrime c := by
  by_cases h : P.asIdeal = ⊥
  · exact Or.inl h
  obtain ⟨c,hc⟩ := linear_of_prime P h
  have he : P = parameterPrime c := PrimeSpectrum.ext hc
  exact Or.inr ⟨c,he,fun d hd => parameterPrime_injective K (hd.symm.trans he)⟩

variable [IsDomain R] (h : Function.Injective (algebraMap (Polynomial K) R))

include h in
/-- Each residue-field fiber is either a localization at nonzero
elements of the family or the tensor product at a scalar point. -/
theorem fiber_cases (P : PrimeSpectrum (Polynomial K)) :
    (P.asIdeal = ⊥ ∧ ∃ M : Submonoid R, M ≤ nonZeroDivisors R ∧
      Nonempty (fiberAt R P ≃+* Localization M)) ∨
    (∃ c : K, P.asIdeal = Ideal.span {X-C c} ∧ Nonempty (fiberAt R P ≃+* fiberPoint R c)) := by
  rcases parameter_cases P with hP | ⟨c,hc,_⟩
  · exact Or.inl ⟨hP,genericSet K R,genericSet_nonzero h,⟨genericFiberEquiv P hP R⟩⟩
  subst P
  exact Or.inr ⟨c,rfl,parameterPrime_equiv R c⟩

include h in
/-- Transfer any ring property invariant under isomorphism from
one localization and the scalar fibers to the entire spectrum. -/
theorem all_fibers (D : ∀ T : Type, [CommRing T] → Prop)
    (transport : ∀ {A B : Type} [CommRing A] [CommRing B], (A ≃+* B) → D A → D B)
    (localize : ∀ M : Submonoid R, M ≤ nonZeroDivisors R → D (Localization M))
    (rational : ∀ c : K, D (fiberPoint R c)) (P : PrimeSpectrum (Polynomial K)) :
    D (fiberAt R P) := by
  rcases fiber_cases h P with ⟨_,M,hM,⟨e⟩⟩ | ⟨c,_,⟨e⟩⟩
  · exact transport e.symm (localize M hM)
  exact transport e.symm (rational c)

end
end CharTwo.Family
