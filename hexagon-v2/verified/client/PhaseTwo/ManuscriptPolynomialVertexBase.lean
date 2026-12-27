import CharTwo.BarGroup

/-! # Polynomiality of the first-kernel cohomology algebra -/

namespace PhaseTwo.ManuscriptPolynomial
open CharTwo
set_option autoImplicit false

/-- The actual derived endomorphism algebra as a polynomial K-algebra. -/
def PolynomialRing {K A : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] (G : AffineGroup K A) : Prop :=
  ∃ n : ℕ, Nonempty (G.FirstExt ≃ₐ[K] MvPolynomial (Fin n) K)

end PhaseTwo.ManuscriptPolynomial
