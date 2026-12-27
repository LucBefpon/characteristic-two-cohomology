import PhaseTwo.ManuscriptLateSpProduct
import CharTwo.SymbolSLCoordinates

/-! # Products of split tori and copies of SL₂ -/

namespace PhaseTwo.ManuscriptPolynomial
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.Symbol
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 1080000
set_option synthInstance.maxHeartbeats 120000

attribute [local instance] tensor_finiteType splitTorus_finiteType SL2.finite_type

def product (K : Type) [Field K] (r : ℕ) : ℕ → PhaseTwo.ManuscriptLate.Sp.Scheme K
  | 0 => ⟨SplitMap.Laurent K r, splitTorus K r⟩
  | n+1 => ⟨SL2.Coord K ⊗[K] (product K r n).coord,
    prodGroup (SL2.group K) (product K r n).group⟩

variable {K A : Type} [Field K] [CommRing A] [Algebra K A]

def IsProduct (G : AffineGroup K A) : Prop :=
  ∃ r n : ℕ, Nonempty (G.Isomorphism (product K r n).group)

end
end PhaseTwo.ManuscriptPolynomial
