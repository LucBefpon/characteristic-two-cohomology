import CharTwo.IncreasingMap

/-! # Strict injections stay injective on Rees and associated graded algebras -/
namespace PhaseTwo.KernelExact
noncomputable section
open CharTwo
set_option autoImplicit false

variable {K R S : Type} [Field K] [CommRing R] [Algebra K R] [CommRing S] [Algebra K S]
  {J : Increasing K R} {P : Increasing K S} {f : R →ₐ[K] S} (hf : J.Preserves P f)

theorem rees_injective (hi : Function.Injective f) : Function.Injective hf.reesMap := by
  intro z w he
  apply Subtype.ext
  apply AddMonoidAlgebra.ext
  apply Finsupp.ext
  intro m
  apply hi
  rw [← hf.coeff,← hf.coeff,he]

theorem gr_injective (href : ∀ m x, f x ∈ P.space m → x ∈ J.space m) :
    Function.Injective hf.grMap := by
  intro z w he
  have hs : hf.grMap (z-w) = 0 := by rw [map_sub,he,sub_self]
  apply sub_eq_zero.mp
  obtain ⟨a,ha⟩ := J.proj_surjective (z-w)
  rw [← ha] at hs ⊢
  have hmem : hf.reesMap a ∈ P.shift := Ideal.Quotient.eq_zero_iff_mem.mp hs
  apply Ideal.Quotient.eq_zero_iff_mem.mpr
  intro m
  apply href
  rw [← hf.coeff]
  exact hmem m

end
end PhaseTwo.KernelExact
