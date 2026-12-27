import PhaseTwo.ManuscriptBoundPolynomial

/-! # Corollary 10.3, the dimension of an affine subalgebra -/
namespace PhaseTwo.ManuscriptBound
noncomputable section
open CharTwo CharTwo.Local
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 650000
variable {K R B : Type} [Field K] [CommRing R] [CommRing B] [Algebra K R] [Algebra K B]

variable [Algebra.FiniteType K R] [Algebra.FiniteType K B]

/-- For each prime chain on the source, pass to a domain quotient of the
target whose contraction lies below the entire chain. -/
theorem dimension_over_closed [IsAlgClosed K] (f : R →ₐ[K] B) (hf : Function.Injective f) :
    ringKrullDim R ≤ ringKrullDim B := by
  rcases subsingleton_or_nontrivial R with hr|hr
  · rw [ringKrullDim_eq_bot_of_subsingleton]
    exact bot_le
  obtain ⟨d,hd⟩ := affine_dim K R
  obtain ⟨p,hp⟩ := Order.le_krullDim_iff.mp hd.ge
  have hl : Ideal.comap f (⊥ : Ideal B) ≤ p.head.asIdeal := by
    intro x hx
    have hx₀ : x = 0 := hf ((show f x = 0 from hx).trans (map_zero f).symm)
    exact hx₀ ▸ p.head.asIdeal.zero_mem
  obtain ⟨Q,_,hQ,h⟩ := Ideal.exists_ideal_comap_le_prime p.head.asIdeal ⊥ hl
  let u := Ideal.quotientMapₐ Q f le_rfl
  have hu : Function.Injective u := Ideal.quotientMap_injective (f := f.toRingHom) (I := Q)
  rw [hd,← hp]
  exact (chain_lower p _ h).trans ((Branch.dim_mono hu).trans (ringKrullDim_quotient_le Q))

/-- The algebraic closure preserves Krull dimension and tensoring by it
preserves injections, without assuming that the original rings or their
scalar extensions are domains or nonzero. -/
theorem subalgebra_dimension (f : R →ₐ[K] B) (hf : Function.Injective f) :
    ringKrullDim R ≤ ringKrullDim B := by
  let L := AlgebraicClosure K
  let g : (L ⊗[K] R) →ₐ[L] (L ⊗[K] B) :=
    Algebra.TensorProduct.map (AlgHom.id L L) f
  have hg : Function.Injective g :=
    PGL2.tensor_injective (f := AlgHom.id K L) (g := f) Function.injective_id hf
  rw [← ABDimension.algebraic_dimension K L R,← ABDimension.algebraic_dimension K L B]
  exact dimension_over_closed g hg

end
end PhaseTwo.ManuscriptBound
