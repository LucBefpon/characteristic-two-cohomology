import CharTwo.SymbolAdjunctionRegular

/-! # Matrix coefficients of algebra actions, with left translation -/
namespace PhaseTwo.GroundSection
noncomputable section
open CharTwo CharTwo.Lattice CharTwo.AffineGroup CharTwo.AffineGroup.Flag.Data
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 650000
variable {K A R : Type} [Field K] [CommRing A] [Algebra K A]
    [CommRing R] [Algebra K R] {G : AffineGroup K A}
    (X : G.AlgebraAction R) (u : R →ₗ[K] K)

abbrev matrix : R →ₗ[K] A := X.rep.inverseCoeff u

theorem matrix_intertwines : X.rep.Intertwines G.leftRegular.rep (matrix X u) :=
  X.rep.inverseCoeff_left u

end
end PhaseTwo.GroundSection
