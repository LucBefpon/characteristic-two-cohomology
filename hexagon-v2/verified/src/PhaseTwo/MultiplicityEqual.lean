import PhaseTwo.MultiplicityVertex

/-!
# Hilbert–Samuel multiplicity and generic reduction of the tangent cone
-/
namespace PhaseTwo.Multiplicity
open CharTwo CharTwo.Symbol Module
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {K R B : Type} [Field K] [CommRing R] [Algebra K R]
    [CommRing B] [Algebra K B]

variable {m : Ideal R} [Algebra.FiniteType K R]

theorem Rational.numerical (h : Rational K m) : Numerical (hilbertSamuel K m) := by
  let := tangent_noetherian K m
  rw [h.jet_count]
  exact count_numerical h.finite_piece (Graded.bot m)

theorem Rational.hasMultiplicity (h : Rational K m) (hm : m ≠ ⊤) :
    ∃ d e, HasMultiplicity K m d e := by
  have ht : (⊥ : Ideal (Tangent m)) ≠ ⊤ := by
    intro hh
    have hz : (1 : Tangent m) = 0 := Ideal.mem_bot.mp ((Ideal.eq_top_iff_one _).mp hh)
    have h₁ : (1 : R) ∈ adic m 0 := Symbol.mem_zero _ _
    rw [← term_one (adic m) h₁,term_eq_zero_iff] at hz
    exact hm ((Ideal.eq_top_iff_one m).mpr (by simpa [adic] using hz))
  have he := h.numerical
  rw [h.jet_count] at he
  obtain ⟨d,e,hp,hd⟩ := he.positive (count_nonneg h.finite_piece _)
    (count_positive h.finite_piece ht)
  refine ⟨d,e.toNat,by omega,?_⟩
  rwa [Int.toNat_of_nonneg hp.le,h.jet_count]

theorem equal_differences [CharP K 2] [IsDomain B] [Algebra.FiniteType K B]
    (hm : Rational K m) (f : Tangent m →ₐ[K] B) (hf : Function.Surjective f)
    (hsq : ∀ x, f x = 0 ↔ x ^ 2 = 0)
    (hk : ∀ x, f x = 0 → ∃ y, f y ≠ 0 ∧ y * x = 0) :
    ∃ d e, HasMultiplicity K m d e ∧ HasMultiplicity K (vertex f) d e := by
  let := tangent_noetherian K m
  let := f.toRingHom.domain_nontrivial
  let : CharP (Tangent m) 2 := (Algebra.charP_iff K _ 2).mp inferInstance
  have hJ : Graded (RingHom.ker f) := Graded.of_squares hsq
  obtain ⟨d,e,hp,hm',hv⟩ := common_difference hm.finite_piece hJ
    (RingHom.ker_isPrime f) (fun x => (hsq x).mp) hk
  refine ⟨d,e.toNat,⟨by omega,?_⟩,by omega,?_⟩
  · rwa [Int.toNat_of_nonneg hp.le,hm.jet_count]
  rwa [Int.toNat_of_nonneg hp.le,vertex_jet_count hm hf hJ]

theorem equal_multiplicities [CharP K 2] [IsDomain B] [Algebra.FiniteType K B]
    (hm : Rational K m) (f : Tangent m →ₐ[K] B) (hf : Function.Surjective f)
    (hsq : ∀ x, f x = 0 ↔ x ^ 2 = 0)
    (hk : ∀ x, f x = 0 → ∃ y, f y ≠ 0 ∧ y * x = 0) :
    multiplicity K m = multiplicity K (vertex f) := by
  obtain ⟨_,_,h,h'⟩ := equal_differences hm f hf hsq hk
  exact h.value.trans h'.value.symm

end
end PhaseTwo.Multiplicity
