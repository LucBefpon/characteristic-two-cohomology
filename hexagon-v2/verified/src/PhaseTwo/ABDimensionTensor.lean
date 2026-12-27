import PhaseTwo.ABDimensionIntegral

/-! # Scalar extension and Krull dimension of affine algebras -/

namespace PhaseTwo.ABDimension
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.Local
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 850000
open Algebra.TensorProduct
variable {K E R S : Type} [Field K] [Field E] [Algebra K E]
    [CommRing R] [Algebra K R] [CommRing S] [Algebra K S]


open MvPolynomial

/-- No finiteness hypothesis on the ring for an algebraic extension. -/
theorem algebraic_dimension (K E R : Type) [Field K] [Field E] [Algebra K E]
    [Algebra.IsIntegral K E] [CommRing R] [Algebra K R] :
    ringKrullDim (E ⊗[K] R) = ringKrullDim R := by
  rw [(Algebra.TensorProduct.comm K E R).toRingEquiv.ringKrullDim]
  apply integral_dimension
  intro a b hab
  apply FamilyFields.includeRight_injective K E R
  exact congrArg (Algebra.TensorProduct.comm K R E) hab

/-- A polynomial ring and its extension have dimension equal to the number of variables. -/
theorem polynomial_dimension (K ι : Type) [Field K] [Finite ι] :
    ringKrullDim (MvPolynomial ι K) = ↑(Nat.card ι) := by
  have h : ringKrullDim K = ↑(0 : ℕ) := by
    rw [Nat.cast_zero, ← ringKrullDimZero_iff_ringKrullDim_eq_zero]
    infer_instance
  rw [mvpoly_dim ι h, add_zero]

/-- The affine normalizing map remains injective and finite after scalar extension. -/
theorem normalized_dimension (E : Type) [Field E] [Algebra K E] {ι : Type} [Finite ι]
    (g : MvPolynomial ι K →ₐ[K] R) (hi : Function.Injective g)
    (hf : g.toRingHom.Finite) : ringKrullDim (E ⊗[K] R) = ringKrullDim R := by
  let e := AlgHom.id K E
  have h' : Function.Injective (Algebra.TensorProduct.map e g) :=
    PGL2.tensor_injective Function.injective_id hi
  have hf' : (Algebra.TensorProduct.map e g).toRingHom.Finite :=
    RingHom.Finite.tensorProductMap (f := e) (g := g) (RingEquiv.refl E).finite hf
  exact (finite_dimension _ h' hf').trans
    ((algebraTensorAlgEquiv K E (σ := ι)).toRingEquiv.ringKrullDim.trans
      ((polynomial_dimension E ι).trans
       ((polynomial_dimension K ι).symm.trans (finite_dimension _ hi hf).symm)))

theorem closed_base_dimension (K E R : Type) [Field K] [IsAlgClosed K] [Field E] [Algebra K E]
    [CommRing R] [Algebra K R] [h : Algebra.FiniteType K R] :
    ringKrullDim (E ⊗[K] R) = ringKrullDim R := by
  cases subsingleton_or_nontrivial R with
  | inl h =>
    let : Subsingleton (E ⊗[K] R) := inferInstance
    rw [ringKrullDim_eq_bot_of_subsingleton, ringKrullDim_eq_bot_of_subsingleton]
  | inr hR =>
    obtain ⟨s,f,hf⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial.mp h
    rw [aeval_unique f] at hf
    obtain ⟨ι,_,w,_,hi,hfin⟩ :=
      Vertex.Normalize.normalize (f ∘ X) (⊤ : Submodule K R) (fun _ => trivial) hf
    exact normalized_dimension E (aeval w) hi hfin

end
end PhaseTwo.ABDimension
