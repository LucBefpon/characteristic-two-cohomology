import CharTwo.BarFunctorSquares
import CharTwo.ComparisonActions

/-!
# Coactions on all five algebras after field extension

The comparison actions on the graded and invariant algebras are
uniquely prescribed by the filtration and inclusions. Transport of
a coaction identity through an equivariant algebra equivalence gives
the remaining scalar-extension identities.
-/

namespace CharTwo.BarFunctor
noncomputable section
set_option autoImplicit false
open scoped TensorProduct
open AffineGroup Symbol Frontier.Tate

variable {K A B : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    {G : AffineGroup K A} {J : AffineGroup K B} (f : G.Hom J)
    (L : Type) [Field L] [Algebra K L]

section

variable {C D E : Type} [CommRing C] [Algebra K C] [CommRing D] [Algebra L D]
    [CommRing E] [Algebra L E]
    {i : B →+* D} {j : C →+* E}
    {X : G.AlgebraAction B} {Y : G.AlgebraAction C}
    {U : (G.extendField L).AlgebraAction D} {V : (G.extendField L).AlgebraAction E}

theorem carry (hi : Scalar.Extends K L i) (hj : Scalar.Extends K L j)
    (a : B ≃ₐ[K] C) (b : D ≃ₐ[L] E)
    (he : ∀ x, b (i x) = j (a x)) (ha : X.Equivariant Y a.toAlgHom)
    (hb : U.Equivariant V b.toAlgHom) (hx : ∀ x, U.ρ (i x) = hi.coactionMap A (X.ρ x))
    (y : C) : V.ρ (j y) = hj.coactionMap A (Y.ρ y) := by
  apply hj.coaction_of_part Y V _ y
  intro u v z
  obtain ⟨x,rfl⟩ := a.surjective z
  rw [← he]
  exact (congrArg (hj.part u) (AlgebraAction.Equivariant.on_rep hb v (i x))).trans
    ((hi.part_natural hj a.toAlgHom b.toAlgHom he u _).trans
    ((congrArg a (hi.part_of_coaction X U hx u v x)).trans
      (AlgebraAction.Equivariant.on_rep ha _ x).symm))

theorem reflect (hi : Scalar.Extends K L i) (hj : Scalar.Extends K L j)
    (a : B ≃ₐ[K] C) (b : D ≃ₐ[L] E)
    (he : ∀ x, b (i x) = j (a x)) (ha : X.Equivariant Y a.toAlgHom)
    (hb : U.Equivariant V b.toAlgHom) (hy : ∀ y, V.ρ (j y) = hj.coactionMap A (Y.ρ y))
    (x : B) : U.ρ (i x) = hi.coactionMap A (X.ρ x) := by
  apply hi.coaction_of_part X U _ x
  intro u v y
  apply a.injective
  refine (hi.part_natural hj a.toAlgHom b.toAlgHom he u _).symm.trans ?_
  refine (congrArg (hj.part u) (AlgebraAction.Equivariant.on_rep hb v (i y)).symm).trans ?_
  change hj.part u (V.rep.action v (b (i y))) = _
  rw [he]
  exact (hj.part_of_coaction Y V hy u v (a y)).trans (AlgebraAction.Equivariant.on_rep ha _ y)

end

variable [CharP K 2] [CharP L 2] [Algebra.FiniteType K A] (h : G.Reductive)

structure ScalarActions : Prop where
  ext : ∀ x, (G.extendField L).extAction.ρ (G.scalarExt L x) =
    (G.scalarExt_extends L).coactionMap A (G.extAction.ρ x)
  tate : ∀ x, (G.extendField L).tateAction.ρ (G.scalarT L x) =
    (G.scalarT_extends L).coactionMap A (G.tateAction.ρ x)
  graded : ∀ x, (h.extendField L).comparisonActions.graded.ρ (G.scalarGrT L x) =
    (G.scalarGrT_extends L).coactionMap A (h.comparisonActions.graded.ρ x)
  cone : ∀ x, (h.extendField L).comparisonActions.cone.ρ (h.scalarConeFirst L x) =
    (h.coneFirst_extends L).coactionMap A (h.comparisonActions.cone.ρ x)
  involution : ∀ x, (h.extendField L).comparisonActions.involution.ρ (h.scalarIFirst L x) =
    (h.involutionFirst_extends L).coactionMap A (h.comparisonActions.involution.ρ x)

theorem scalarActions : ScalarActions L h := by
  have hk := h.compatible h.maps h.comparisonActions
  have hl := (h.extendField L).compatible (h.extendField L).maps (h.extendField L).comparisonActions
  refine ⟨G.scalarExt_coaction L,G.scalarT_coaction L,?_,?_,?_⟩
  · exact reflect L (G.scalarGrT_extends L) (G.scalarExt_extends L)
      h.extSymbol (h.extendField L).extSymbol (h.scalarExt_symbol L)
      hk.symbol.forward hl.symbol.forward (G.scalarExt_coaction L)
  · exact carry L (G.scalarExt_extends L) (h.coneFirst_extends L)
      h.extEvaluation (h.extendField L).extEvaluation (h.scalarExt_eval L)
      hk.cup.forward hl.cup.forward (G.scalarExt_coaction L)
  · exact carry L (G.scalarT_extends L) (h.involutionFirst_extends L)
      h.tateEvaluation (h.extendField L).tateEvaluation (h.scalarIFirst_eval L)
      hk.tate.forward hl.tate.forward (G.scalarT_coaction L)

end
end CharTwo.BarFunctor
