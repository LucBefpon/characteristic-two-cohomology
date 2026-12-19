import CharTwo.VertexMatrixConeInvolutions
import CharTwo.DerivedNaturality

/-!
# Theorem A with the matrix realization of its two targets

The comparison on self-Ext is restriction of polynomial cocycles to
the reduced matrix nullcone. Both invariant algebras are specified
by entrywise equations and conjugation over all test algebras.
-/
namespace CharTwo.AffineGroup.Representation
open Frontier.Tate
noncomputable section
set_option autoImplicit false

variable {K A M B C ι : Type} [Field K] [CommRing A] [Algebra K A]
    [AddCommGroup M] [Module K M] [CommRing B] [Algebra K B] [CommRing C] [Algebra K C]
    {G : AffineGroup K A}

theorem rational_subalgebra {X : G.AlgebraAction B} {Z : G.AlgebraAction C}
    {U : Subalgebra K C} {e : B ≃ₐ[K] U}
    (he : X.Equivariant Z (U.val.comp e.toAlgHom)) :
    ∃ Y : G.AlgebraAction U, Y.Equivariant Z U.val ∧ RationalIso X Y e := by
  obtain ⟨Y,hy⟩ := AlgebraAction.exists_of_injective X e.symm.toAlgHom e.symm.injective
    (fun _ _ => e.symm.surjective _)
  have hr : RationalIso X Y e :=
    rationalIso_of_equivariant (AlgebraAction.Equivariant.reverse (e := e.symm) hy)
  refine ⟨Y,AlgebraAction.equivariant_action.mpr ?_,hr⟩
  intro u y
  obtain ⟨x,rfl⟩ := e.surjective y
  exact (AlgebraAction.Equivariant.on_rep he u x).trans
    (congrArg U.val (AlgebraAction.Equivariant.on_rep hr.forward u x).symm)

namespace ClosedInGL
variable [CharP K 2] [Algebra.FiniteType K A] [Fintype ι] [DecidableEq ι]
    {V : G.Representation M} {b : Module.Basis ι K M} (h : V.ClosedInGL b) (r : G.Reductive)

def matrixExt : G.FirstExt ≃ₐ[K] V.matrixInvariants b (V.universalMatrix b) :=
  r.extEvaluation.trans (h.invariantEquiv r.smooth).symm

theorem matrixExt_val (x : G.FirstExt) :
    h.coneRingEquiv (h.matrixExt r x).val = (r.extEvaluation x).val :=
  congrArg Subtype.val ((h.invariantEquiv r.smooth).apply_symm_apply (r.extEvaluation x))

theorem matrixExt_degree (q : ℕ) (x : G.FirstExt) :
    (h.matrixExt r x).val ∈ V.matrixDegree b q ↔ x ∈ G.FirstExtq q := by
  rw [←h.coneRingEquiv_degree,h.matrixExt_val,r.extEvaluation_degree]

theorem matrixExt_cycle (z : G.polyD.cycles) (p : MatPoly ι K)
    (hp : V.tangentRestriction b p = z.val) :
    (h.matrixExt r (G.extComparison.symm (G.polyD.cls z))).val = V.matrixQuotient b p := by
  apply h.coneRingEquiv.injective
  rw [matrixExt_val,r.extEvaluation_cycle,coneRingEquiv_mk,matrixToCone,AlgHom.comp_apply,hp]

theorem matrixExt_all_cycles (z : G.polyD.cycles) :
    ∃ p : MatPoly ι K, V.tangentRestriction b p = z.val ∧
      (h.matrixExt r (G.extComparison.symm (G.polyD.cls z))).val = V.matrixQuotient b p := by
  obtain ⟨p,hp⟩ := h.faithful.tangent_surjective b z.val
  exact ⟨p,hp,h.matrixExt_cycle r z p hp⟩

theorem matrixExt_rational :
    ∃ Y : G.AlgebraAction (V.matrixInvariants b (V.universalMatrix b)),
      Y.Equivariant (h.matrixAction r.smooth) (V.matrixInvariants b (V.universalMatrix b)).val ∧
        RationalIso G.extAction Y (h.matrixExt r) := by
  obtain ⟨Y,hy,he⟩ := r.extEvaluation_rational
  apply rational_subalgebra
  apply AlgebraAction.equivariant_action.mpr
  intro u x
  apply h.coneRingEquiv.injective
  change h.coneRingEquiv ((h.matrixAction r.smooth).rep.action u (h.matrixExt r x).val) =
    h.coneRingEquiv (h.matrixExt r (G.extAction.rep.action u x)).val
  rw [←AlgEquiv.coe_toAlgHom,←AlgebraAction.Equivariant.on_rep (h.matrix_equivariant r.smooth)]
  simp only [AlgEquiv.coe_toAlgHom,h.matrixExt_val]
  exact (AlgebraAction.Equivariant.on_rep hy u _).trans
    (congrArg Subtype.val (AlgebraAction.Equivariant.on_rep he.forward u x))

def matrixTate : G.T ≃ₐ[K] V.matrixInvariants b (V.matrixI b) :=
  r.tateEvaluation.trans (Subalgebra.equivOfEq _ _ (h.involution_invariants r.smooth).symm)

theorem matrixTate_val (x : G.T) :
    (h.matrixTate r x).val = (r.tateEvaluation x).val := rfl

theorem matrixTate_fixed (z : fixedRing G.σ.toRingHom) :
    (h.matrixTate r (Symbol.cls G.σ.toRingHom z)).val = Inversion.restrict G.σ z.val :=
  r.tateEvaluation_fixed z

theorem matrixTate_rational :
    ∃ Y : G.AlgebraAction (V.matrixInvariants b (V.matrixI b)),
      Y.Equivariant (G.involutionAction r.smooth) (V.matrixInvariants b (V.matrixI b)).val ∧
        RationalIso G.tateAction Y (h.matrixTate r) :=
  rational_subalgebra (G.evalT_rational r.smooth)

end ClosedInGL
end
end CharTwo.AffineGroup.Representation
