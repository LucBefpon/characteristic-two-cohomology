import CharTwo.LocalQuotient
import CharTwo.LocalPairedBound

/-!
# Local bound and equality for a restricted Lie algebra

The only additional conditions on the square-zero point are that
the image of ad x is restricted and that the cohomology of the
centralizer quotient is a domain. The filtration in the conclusion is
by cochain orders, as identified in `CharTwo.Local.point_order`.
-/

namespace CharTwo.Restricted
noncomputable section
open Local
set_option autoImplicit false

variable {K W V ι I J : Type} [Field K] [AddCommGroup W] [Module K W]
    [NonUnitalRing V] [Module K V] [IsScalarTower K V V] [SMulCommClass K V V] [CharP K 2]
    (P : Restricted K W V ι) [Fintype ι] (x : W) (hx : P.squareMap x = 0)
    [Fintype I] [Fintype J] (B : Operator.Bases (P.central x hx) I J)
    (hs : P.Stable x) [IsDomain (P.quotientD x hx B hs).H]

local notation "E" => P.quotientD x hx B hs

local instance : CommRing (MvPolynomial I (E).H) := outerCommRing I (E).H

theorem local_bound :
    ringKrullDim (Vertex.PointLocal (P.zeroOf x hx)) ≤
      ↑(Module.finrank K (LinearMap.range (P.ad x))) + ringKrullDim (E).H := by
  have hd : Module.finrank K (LinearMap.range (P.ad x)) = Nat.card I :=
    Module.finrank_eq_nat_card_basis B.img
  rw [hd]
  exact paired_bound (P.chartAt x hx B) (P.quotient_model x hx B hs)

theorem local_equality (he : ↑(Module.finrank K (LinearMap.range (P.ad x))) +
    ringKrullDim (E).H ≤ ringKrullDim (Vertex.PointLocal (P.zeroOf x hx))) :
    IsDomain (Vertex.PointLocal (P.zeroOf x hx)) ∧
    GradedAt (A := P.D.H) (K := K) (L P.D (cochainIdeal (P.basis.repr x)))
      (Vertex.pointIdeal (P.zeroOf x hx)) (Weighted (I := I) (E)) := by
  have hd : Module.finrank K (LinearMap.range (P.ad x)) = Nat.card I :=
    Module.finrank_eq_nat_card_basis B.img
  rw [hd] at he
  exact paired_equality (P.chartAt x hx B) (P.quotient_model x hx B hs) he

end
end CharTwo.Restricted
