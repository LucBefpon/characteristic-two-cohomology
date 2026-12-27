import PhaseTwo.ABFamilyAction
import PhaseTwo.ABFamilySystem

/-! # The functor of equivariant multiplicative splittings -/

namespace PhaseTwo.ABFamily
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.Canonical
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 850000
open CharTwo.Extension.ConstantRees CharTwo.Extension.TangentAndRees

variable {K A : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] {G : AffineGroup K A}
    {S : Type} [CommRing S] [Algebra K S]
open Algebra.TensorProduct

/-- The extension of the intrinsic order filtration to the parameter algebra. -/
def order (G : AffineGroup K A) (S : Type) [CommRing S] [Algebra K S] (q : ℕ) :
    Ideal (S ⊗[K] G.T) :=
  (G.F q).map (includeRight : G.T →ₐ[K] S ⊗[K] G.T)

/-- The actual symbol condition over S. Each homogeneous x is lifted modulo
the extended next order to a pure tensor represented by any lift of x over K.
The criterion is independent of a choice of splitting. -/
def Lifts (red : G.Reductive) (f : S ⊗[K] G.FirstExt →ₐ[S] S ⊗[K] G.T) : Prop :=
  ∀ q, ∀ x ∈ G.FirstExtq q, ∃ a : G.T, ∃ ha : a ∈ G.orderAt (q : ℤ),
    red.orderSumSymbol (G.orderTerm q a ha) = x ∧
    f (1 ⊗ₜ[K] x) - 1 ⊗ₜ[K] a ∈ order G S (q+1)

/-- S-algebra homomorphisms. Neither an inverse nor flatness, reducedness,
finite generation or nontriviality of S is imposed. -/
structure IsFamily (red : G.Reductive)
    (f : S ⊗[K] G.FirstExt →ₐ[S] S ⊗[K] G.T) : Prop where
  equivariant : (action S G.extAction).Equivariant (action S G.tateAction) (f.restrictScalars K)
  lifts : Lifts red f

def constant (red : G.Reductive) (S : Type) [CommRing S] [Algebra K S] :
    S ⊗[K] G.FirstExt ≃ₐ[S] S ⊗[K] G.T :=
  Algebra.TensorProduct.congr (AlgEquiv.refl : S ≃ₐ[S] S) (splitting red)

theorem constant_tmul (red : G.Reductive) (s : S) (x : G.FirstExt) :
    constant red S (s ⊗ₜ[K] x) = s ⊗ₜ[K] splitting red x := by
  rw [constant, Algebra.TensorProduct.congr_apply, Algebra.TensorProduct.map_tmul]
  rfl

theorem constant_family (red : G.Reductive) (S : Type) [CommRing S] [Algebra K S] :
    IsFamily red (constant red S).toAlgHom := by
  refine ⟨equivariant S (splitting_spec red).equivariant.forward, ?_⟩
  intro q x hx
  refine ⟨splitting red x, (G.orderAt_nat q).symm ▸ (splitting_spec red).mem_F hx,
    (splitting_spec red).symbol_apply hx, ?_⟩
  rw [AlgEquiv.coe_toAlgHom, constant_tmul, sub_self]
  exact Ideal.zero_mem _

end
end PhaseTwo.ABFamily
