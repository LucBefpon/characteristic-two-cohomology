import PhaseTwo.SquarePairDominant

/-! # Pairing at a generic point implies ordinary equivariance on function fields -/
namespace PhaseTwo.SquarePair
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.Extension.TangentAndRees
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 750000
open Rep CharTwo.AffineGroup.AlgebraAction

abbrev generic (K B : Type) [Field K] [CommRing B] [Algebra K B] [IsDomain B] :
    B →ₐ[K] FractionRing B := IsScalarTower.toAlgHom K B _

variable {K A : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] {G : AffineGroup K A} (red : G.Reductive)
variable [IsDomain G.Cone] [IsDomain G.Involutions]

omit [CharP K 2] [Algebra.FiniteType K A] [IsDomain G.Cone] [IsDomain G.Involutions] in
theorem generic_act {B : Type} [CommRing B] [Algebra K B] [IsDomain B]
    (Y : G.AlgebraAction B) (g : G.Point K) :
    (fractionAct Y g).comp (generic K B) = (generic K B).comp (Y.act g) :=
  AlgHom.ext fun b => fractionAct_base Y g b

omit [IsDomain G.Involutions] in
theorem forward_rational {f : G.Involutions →ₐ[K] FractionRing G.Cone}
    (h : Paired red (generic K G.Cone) f) :
    FieldRational (G.involutionAction red.smooth) (G.coneAction red.smooth) := by
  refine ⟨f,h.injective_iff.mp (IsFractionRing.injective G.Cone _),?_⟩
  intro g b
  have u := h.act (base (FractionRing G.Cone) g)
  have v := h.map (fractionAct (G.coneAction red.smooth) g)
  rw [acts_on_base,acts_on_base] at u
  rw [generic_act] at v
  exact DFunLike.congr_fun (u.right v) b

omit [IsDomain G.Cone] in
theorem backward_rational {f : G.Cone →ₐ[K] FractionRing G.Involutions}
    (h : Paired red f (generic K G.Involutions)) :
    FieldRational (G.coneAction red.smooth) (G.involutionAction red.smooth) := by
  refine ⟨f,h.injective_iff.mpr (IsFractionRing.injective G.Involutions _),?_⟩
  intro g a
  have u := h.act (base (FractionRing G.Involutions) g)
  have v := h.map (fractionAct (G.involutionAction red.smooth) g)
  rw [acts_on_base,acts_on_base] at u
  rw [generic_act] at v
  exact DFunLike.congr_fun (u.left v) a

end
end PhaseTwo.SquarePair
