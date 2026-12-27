import PhaseTwo.OrbitFieldGradedLocalSquareMarks
import PhaseTwo.ABDimensionTensor
import PhaseTwo.OrbitFieldLength

/-! # The full tangent ring of a regular rational mark is a polynomial ring -/

namespace PhaseTwo.OrbitFieldGradedLocal
noncomputable section
open CharTwo CharTwo.Symbol Multiplicity
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 780000

variable {K L A B : Type} [Field K] [Field L] [Algebra K L]
    [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    {m : Ideal A} {n : Ideal B}


open AffineGroup.OrbitRank MvPolynomial Module

variable (q : A →ₐ[K] K)

def Regular (q : A →ₐ[K] K) : Prop :=
  letI := RingHom.ker_isPrime q
  ringKrullDim (Localization.AtPrime (RingHom.ker q)) = ↑(finrank K (tangentSpace q))

theorem local_le_tangent [Algebra.FiniteType K A] :
    letI := RingHom.ker_isPrime q
    ringKrullDim (Localization.AtPrime (RingHom.ker q)) ≤
      ringKrullDim (Tangent (RingHom.ker q)) := by
  let := Algebra.FiniteType.isNoetherianRing K A
  let : IsNoetherianRing (rees (adic (RingHom.ker q))) :=
    inferInstanceAs (IsNoetherianRing (reesAlgebra (RingHom.ker q)))
  exact Local.local_dim_le _ ⟨RingHom.ker q,RingHom.ker_isPrime q⟩ (by rw [adic,pow_one])

variable {ι : Type} (b : Basis ι K (piece K (RingHom.ker q) 1))

def evaluate : MvPolynomial ι K →ₐ[K] Tangent (RingHom.ker q) :=
  aeval fun i => (b i).val

theorem evaluate_X (i : ι) : evaluate q b (X i) = (b i).val :=
  aeval_X _ _

theorem evaluate_surjective : Function.Surjective (evaluate q b) := by
  have he : (evaluate q b).range = ⊤ := by
    apply generated q
    intro x hx
    let f := (piece K (RingHom.ker q) 1).subtype
    have hi : (⊤ : Submodule K (piece K (RingHom.ker q) 1)) ≤
        (evaluate q b).range.toSubmodule.comap f := by
      rw [← b.span_eq]
      apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      exact ⟨X i,evaluate_X q b i⟩
    exact hi (show (⟨x,hx⟩ : piece K (RingHom.ker q) 1) ∈
      (⊤ : Submodule K (piece K (RingHom.ker q) 1)) from trivial)
  intro x
  exact (show x ∈ (evaluate q b).range by rw [he]; trivial)

variable [Algebra.FiniteType K A] [Fintype ι]

theorem evaluate_injective (hr : Regular q) : Function.Injective (evaluate q b) := by
  have hs : Local.Squares (evaluate q b).toRingHom :=
    fun x => evaluate_surjective q b (x^2)
  apply Local.injective_of_dim hs.strict
  apply le_trans _ (local_le_tangent q)
  have ht := Cone.first_rank q
  rw [ABDimension.polynomial_dimension,Nat.card_eq_fintype_card,
    ← finrank_eq_card_basis b,ht]
  exact hr.ge

def polynomialIso (hr : Regular q) : MvPolynomial ι K ≃ₐ[K] Tangent (RingHom.ker q) :=
  AlgEquiv.ofBijective (evaluate q b) ⟨evaluate_injective q b hr,evaluate_surjective q b⟩

end
end PhaseTwo.OrbitFieldGradedLocal
