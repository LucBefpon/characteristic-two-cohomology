import CharTwo.LocalJetAdjoint
import CharTwo.LocalProposition

/-!
# The local proposition at smooth group points

A smooth group automatically satisfies stability of the tangent
image under restricted square. This removes the stability hypothesis
from the local bound and the equality criterion.
-/

namespace CharTwo.AffineGroup
noncomputable section
open Local
set_option autoImplicit false

variable {K A : Type} [Field K] [CommRing A] [Algebra K A] [CharP K 2]
    [Algebra.FiniteType K A] (G : AffineGroup K A)

/-- The bracket used in the polynomial model is the bracket in the
distribution algebra of G itself. -/
theorem model_ad (x y : G.lie) :
    (G.model.ad x y).val = x.val * y.val + y.val * x.val := by
  have h := G.model.squareMap_add x y
  rw [model_rsq, model_rsq, model_rsq] at h
  have he := congrArg (fun u : G.lie => u.val) h
  change (x.val + y.val) * (x.val + y.val) =
    x.val * x.val + y.val * y.val + (G.model.ad x y).val at he
  rw [add_mul, mul_add, mul_add, add_comm (y.val * x.val), add_add_add_comm] at he
  exact (add_left_cancel he).symm

theorem stable_image (s : G.Smooth) (x : G.lie) (hx : G.rsq x = 0) : G.model.Stable x := by
  intro v
  have h : x.val * x.val = 0 := congrArg (fun y : G.lie => y.val) hx
  obtain ⟨w,hw⟩ := Jet.adj_square G s x h v
  refine ⟨w, Subtype.ext ?_⟩
  rw [G.model_rsq, G.model_ad]
  change _ = (G.model.ad x v).val * (G.model.ad x v).val
  rw [G.model_ad, hw]

variable (x : G.lie) (hx : G.rsq x = 0)

include hx
theorem model_zero : G.model.squareMap x = 0 := (G.model_rsq x).trans hx

def centralizerOperator : Operator K G.lie := G.model.central x (G.model_zero x hx)

def centralizerBases : Operator.Bases (G.centralizerOperator x hx)
    (G.centralizerOperator x hx).U (G.centralizerOperator x hx).Z :=
  let := G.finite_lie
  (G.centralizerOperator x hx).chosen

abbrev centralizerQuotient := (G.centralizerOperator x hx).Residue

abbrev quotientD (s : G.Smooth) :
    Differential K (Local.Q (G.centralizerOperator x hx).Z K) :=
  G.model.quotientD x (G.model_zero x hx) (G.centralizerBases x hx) (G.stable_image s x hx)

theorem poly_zeroOf : Vertex.ZeroOf G.polyD (G.lieBasis.repr x) :=
  G.model.zeroOf x (G.model_zero x hx)

abbrev PolyLocal := Vertex.PointLocal (G.poly_zeroOf x hx)

variable (s : G.Smooth) [IsDomain (G.quotientD x hx s).H]

local instance : CommRing (MvPolynomial (G.centralizerOperator x hx).U (G.quotientD x hx s).H) :=
  outerCommRing (G.centralizerOperator x hx).U (G.quotientD x hx s).H

abbrev outerAlgebra (K I R : Type) [Field K] [CommRing R] [Algebra K R] :
    Algebra K (MvPolynomial I R) := inferInstance

local instance : Algebra K (MvPolynomial (G.centralizerOperator x hx).U (G.quotientD x hx s).H) :=
  outerAlgebra K (G.centralizerOperator x hx).U (G.quotientD x hx s).H

theorem local_bound :
    ringKrullDim (G.PolyLocal x hx) ≤
      ↑(Module.finrank K (LinearMap.range (G.model.ad x))) + ringKrullDim (G.quotientD x hx s).H :=
  G.model.local_bound x (G.model_zero x hx) (G.centralizerBases x hx) (G.stable_image s x hx)

theorem local_equality (he : ↑(Module.finrank K (LinearMap.range (G.model.ad x))) +
    ringKrullDim (G.quotientD x hx s).H ≤ ringKrullDim (G.PolyLocal x hx)) :
    IsDomain (G.PolyLocal x hx) ∧
    GradedAt (A := G.polyD.H) (K := K) (L G.polyD (cochainIdeal (G.lieBasis.repr x)))
      (Vertex.pointIdeal (G.poly_zeroOf x hx))
      (Weighted (I := (G.centralizerOperator x hx).U) (G.quotientD x hx s)) :=
  G.model.local_equality x (G.model_zero x hx) (G.centralizerBases x hx)
    (G.stable_image s x hx) he

end
end CharTwo.AffineGroup
