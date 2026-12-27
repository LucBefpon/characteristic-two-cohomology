import PhaseTwo.OrbitFieldGradedLocalRegularity

/-! # Ground reduced cones and homogeneous isomorphisms after extension -/

namespace PhaseTwo.OrbitFieldGradedLocal
noncomputable section
open CharTwo CharTwo.Symbol Multiplicity
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 780000

variable {K L A B : Type} [Field K] [Field L] [Algebra K L]
    [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    {m : Ideal A} {n : Ideal B}


def GeometricDomain (K A : Type) [Field K] [CommRing A] [Algebra K A] : Prop :=
  ∀ (P : Type) [Field P] [Algebra K P], IsDomain (P ⊗[K] A)

def ReducedDomain (K E A : Type) [Field K] [Field E] [Algebra K E] [CommRing A] [Algebra K A] :
    Prop :=
  GeometricDomain E (Reduced (E ⊗[K] A))

def FreshIso (K E : Type) [Field K] [Field E] [Algebra K E] [Algebra K A] [Algebra K B]
    (m : Ideal A) (n : Ideal B) : Prop :=
  ∃ e : Reduced (E ⊗[K] Reduced (Tangent m)) ≃ₐ[E] E ⊗[K] Tangent n, ∀ r,
      e '' (Ideal.Quotient.mk (nilradical (E ⊗[K] Reduced (Tangent m))) ''
        ((reducedPart K m r).baseChange E : Set _)) = (part K E n r : Set _)

def ScalarIso (K E : Type) [Field K] [Field E] [Algebra K E] [Algebra K A] [Algebra K B]
    (m : Ideal A) (n : Ideal B) : Prop :=
  ∃ e : E ⊗[K] Reduced (Tangent m) ≃ₐ[E] E ⊗[K] Tangent n, ∀ r,
    e '' ((reducedPart K m r).baseChange E : Set _) = (part K E n r : Set _)

variable {u : L ⊗[K] Tangent m →ₐ[L] L ⊗[K] Tangent n}

theorem Comparison.fresh (hu : Comparison u) : FreshIso K L m n :=
  ⟨hu.afterReduction,hu.afterReduction_image⟩

theorem Comparison.scalar [CharP K 2] [Algebra.IsSeparable K L]
    (hu : Comparison u) : ScalarIso K L m n := by
  have he := nil_separable (Scalar.Extends.original K L (Tangent m))
  exact ⟨hu.afterStable he,hu.afterStable_image he⟩

end
end PhaseTwo.OrbitFieldGradedLocal
