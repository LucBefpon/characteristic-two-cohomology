import CharTwo.LocalFlag
import CharTwo.VertexNormalize
import CharTwo.VertexCharacters

/-!
# Dimension at closed points of an irreducible affine variety

Linear Noether normalization gives a finite embedding of a polynomial
algebra. The upper bound is incomparability. The opposite inequality
lifts a polynomial flag ending at the contraction of the closed point.
-/

namespace CharTwo.Local
noncomputable section
open MvPolynomial
set_option autoImplicit false

variable {I K A : Type} [Finite I] [Field K] [IsAlgClosed K] [CommRing A] [IsDomain A]

theorem finite_point_dim (f : MvPolynomial I K →+* A)
    (hf : Function.Injective f) (hfin : f.Finite) (M : Ideal A) [M.IsMaximal] :
    ringKrullDim (Localization.AtPrime M) = ↑(Nat.card I) ∧
      ringKrullDim A = ↑(Nat.card I) := by
  let := f.toAlgebra
  let := UniqueFactorizationMonoid.toGCDMonoid (MvPolynomial I K)
  let : Module.Finite (MvPolynomial I K) A := hfin
  let := Algebra.IsIntegral.of_finite (MvPolynomial I K) A
  let : Module.IsTorsionFree (MvPolynomial I K) A :=
    Module.isTorsionFree_iff_algebraMap_injective.mpr hf
  let P := Ideal.under (MvPolynomial I K) M
  let : P.IsMaximal := Ideal.isMaximal_under_of_isIntegral_of_isMaximal M
  obtain ⟨g,hg⟩ := Vertex.maximal_character K P
  rw [aeval_unique g] at hg
  have h : ringKrullDim (Localization.AtPrime M) = ↑(Nat.card I) :=
    (local_dim_integral (R := MvPolynomial I K) M).trans (poly_point_dim _ P hg.le)
  refine ⟨h,le_antisymm (integral_dim_le (R := MvPolynomial I K) |>.trans ?_)
    (h.ge.trans (at_dim_le M))⟩
  have h₀ : ringKrullDim K = ↑(0 : ℕ) := by
    rw [Nat.cast_zero, ← ringKrullDimZero_iff_ringKrullDim_eq_zero]
    infer_instance
  rw [mvpoly_dim I h₀, add_zero]

theorem closed_point_dim (K : Type) [Field K] [IsAlgClosed K] [Algebra K A]
    [h : Algebra.FiniteType K A] (M : Ideal A) [M.IsMaximal] :
    ringKrullDim (Localization.AtPrime M) = ringKrullDim A := by
  obtain ⟨s,f,hf⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial.mp h
  rw [aeval_unique f] at hf
  obtain ⟨σ,_,w,_,hi,hfin⟩ :=
    Vertex.Normalize.normalize (f ∘ X) (⊤ : Submodule K A) (fun _ => trivial) hf
  obtain ⟨h₁,h₂⟩ := finite_point_dim (aeval (R := K) w).toRingHom hi hfin M
  exact h₁.trans h₂.symm

end
end CharTwo.Local
