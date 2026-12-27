import PhaseTwo.ManuscriptEarlyLocalDomain
import PhaseTwo.MultiplicityKrull
import CharTwo.LocalAffineDimension
import PhaseTwo.MultiplicityLocalProduct

/-! # The Krull dimension of the local ring in Proposition 4.3 -/

namespace PhaseTwo.Manuscript.Local
noncomputable section
open CharTwo CharTwo.Local PhaseTwo.Multiplicity
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {K A B : Type} [Field K] [CommRing A] [CommRing B] [Algebra K A] [Algebra K B]

namespace Arrow
open Germ
variable {x : A →ₐ[K] K} {y : B →ₐ[K] K} (a : Arrow x y)

variable [Algebra.FiniteType K A] [Algebra.FiniteType K B]

include a in
theorem dimension : ringKrullDim (RingAt x) = ringKrullDim (RingAt y) := by
  let := RingHom.ker_isMaximal_of_surjective _ (point_surj x)
  let := RingHom.ker_isMaximal_of_surjective _ (point_surj y)
  obtain ⟨d,e,he⟩ := (point_rational x).hasMultiplicity (point_proper _)
  have he' : HasMultiplicity K (RingHom.ker y) d e :=
    ⟨he.1,by rw [← a.jet.hilbert,a.point]; exact he.2⟩
  exact (he.krull (point_rational x)).trans (he'.krull (point_rational y)).symm

theorem product_dimension [IsAlgClosed K] [IsDomain B] {n : ℕ}
    (f : Arrow x (origin y n)) :
    ringKrullDim (RingAt x) = ↑n + ringKrullDim B := by
  let := RingHom.ker_isMaximal_of_surjective _ (point_surj (origin y n))
  let := isJacobsonRing_of_finiteType (A := K) (B := B)
  let : IsNoetherianRing B := Algebra.FiniteType.isNoetherianRing K B
  obtain ⟨d,hd⟩ := affine_dim K B
  refine f.dimension.trans ((closed_point_dim K (RingHom.ker (origin y n))).trans ?_)
  rw [mvpoly_dim_fin hd,hd,Nat.cast_add,add_comm]

end Arrow

end
end PhaseTwo.Manuscript.Local
