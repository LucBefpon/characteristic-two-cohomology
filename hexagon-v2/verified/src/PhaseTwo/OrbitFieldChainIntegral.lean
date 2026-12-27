import PhaseTwo.OrbitFieldChainGeometricImage
import CharTwo.DescentSmooth

/-! # Smoothness and geometric connectedness of the canonical image -/

namespace PhaseTwo.OrbitFieldChain
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.AlgebraAction
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 820000
variable {K A B : Type} [Field K] [CommRing A] [Algebra K A] {G : AffineGroup K A}
    [CommRing B] [Algebra K B]
open Algebra.TensorProduct Orbit
variable [CharP K 2] {X : G.AlgebraAction B} {p : B →ₐ[K] K}


def IntegralImage (X : G.AlgebraAction B) (p : B →ₐ[K] K) : Prop :=
  ∀ (L : Type) [Field L] [Algebra K L] [IsAlgClosed L],
    IsDomain (L ⊗[K] (twistSubgroup X p).Coord)

variable [Algebra.FiniteType K A]

theorem image_finite (X : G.AlgebraAction B) (p : B →ₐ[K] K) :
    Algebra.FiniteType K (twistSubgroup X p).Coord := by
  let : Algebra.FiniteType K (Relative.Twist K A) :=
    Algebra.FiniteType.baseChange (R := K) (A := A) (Relative.Scalars K)
  exact Algebra.FiniteType.of_surjective _ (twistSubgroup X p).immersion

variable (h : IntegralImage X p)
include h

theorem IntegralImage.smooth : (twistSubgroup X p).scheme.Smooth := by
  let L := AlgebraicClosure K
  let := charP_of_injective_algebraMap (algebraMap K L).injective 2
  let := image_finite X p
  let := h L
  apply Smooth.descend (L := L)
  intro R S _ _ _ _ q
  exact ((twistSubgroup X p).scheme.extendField L).smooth_of_domain q

theorem IntegralImage.connected : (twistSubgroup X p).scheme.GeometricallyConnected := by
  intro L _ _ _
  let := image_finite X p
  let := h L
  let J := (twistSubgroup X p).scheme
  have hc := ((J.extendField L).separating_of_reduced.geometric L).restrictPoint_image L
  rwa [Set.image_univ,(J.restrictPoint L L).surjective.range_eq] at hc

theorem IntegralImage.domain (L : Type) [Field L] [Algebra K L] :
    IsDomain (L ⊗[K] (twistSubgroup X p).Coord) := by
  let := image_finite X p
  let := charP_of_injective_algebraMap (algebraMap K L).injective 2
  exact Smooth.domain (G := (twistSubgroup X p).scheme.extendField L)
    (Smooth.extendField (G := (twistSubgroup X p).scheme) L h.smooth) (h.connected.extendField L)

end
end PhaseTwo.OrbitFieldChain
