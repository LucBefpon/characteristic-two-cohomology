import PhaseTwo.Splitting
import CharTwo.CentralImages
import CharTwo.SymbolPGLConjugate
import Extension.TangentAndRees

/-!
# The rank-one splitting in Example 7.4

On the off-diagonal coordinates the extra trace term in conjugation
is an inversion transfer. This identifies the conjugation action on
their Tate classes with the one on the corresponding Ext generators.
The order symbols and uniqueness then determine the splitting.
-/

namespace PhaseTwo.Manuscript
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.PGL2 CharTwo.Extension.ConstantRees
open MvPolynomial
set_option autoImplicit false
set_option maxHeartbeats 1000000

variable (K : Type) [Field K] [CharP K 2]

private def rankOneSplit : (S K).FirstExt ≃ₐ[K] (S K).T :=
  (SL2.cohomology K).symm.trans (SL2.tate K)

private theorem rankOneSplit_apply (p : SL2.P K) :
    rankOneSplit K (SL2.cohomology K p) = SL2.tate K p := by
  rw [rankOneSplit, AlgEquiv.trans_apply, AlgEquiv.symm_apply_apply]

private theorem eval_off (i : Fin 2) :
    (S K).evalT (SL2.tate K (X i)) = Inversion.restrict (S K).σ (SL2.off K i) := by
  rw [← SL2.bc_X]
  rfl

variable [IsAlgClosed K]

theorem tate_off_action (g : (S K).Point K) (i : Fin 2) :
    (S K).tateAction.act g (SL2.tate K (X i)) =
      (g.eval (coefficient K i 0))^2 • SL2.tate K (X 0) +
      (g.eval (coefficient K i 1))^2 • SL2.tate K (X 1) := by
  apply linear_pair K (S K).evalT.toLinearMap
    (Extension.TangentAndRees.evalT_injective (SL2.reductive K))
  have ht : Inversion.restrict (S K).σ (SL2.t K) = 0 := by
    rw [← SL2.trace_transfer, map_add, Inversion.restrict_apply]
    exact twice K _
  simp only [AlgHom.toLinearMap_apply, tate_act, actT, Hom.evalT_natural, eval_off,
    Hom.pullI_restrict, conjugate_off, map_add, map_smul, ht, smul_zero, add_zero]
  rfl

private theorem rankOneSplit_rational :
    RationalIso (S K).extAction (S K).tateAction (rankOneSplit K) := by
  apply rationalIso_of_equivariant
  apply AlgebraAction.equivariant_of_points
    ((S K).separating_of_smooth (SL2.reductive K).smooth)
  intro g x
  have he :
      ((S K).tateAction.act g).comp
        ((rankOneSplit K).toAlgHom.comp (SL2.cohomology K).toAlgHom) =
      (rankOneSplit K).toAlgHom.comp
        (((S K).extAction.act g).comp (SL2.cohomology K).toAlgHom) := by
    apply MvPolynomial.algHom_ext
    intro i
    change (S K).tateAction.act g (rankOneSplit K (SL2.cohomology K (X i))) =
      rankOneSplit K ((S K).extAction.act g (slGenerator K i))
    rw [rankOneSplit_apply, tate_off_action, conjugate_generator, map_add, map_smul,
      map_smul, slGenerator, slGenerator, rankOneSplit_apply, rankOneSplit_apply]
  obtain ⟨p, rfl⟩ := (SL2.cohomology K).surjective x
  exact DFunLike.congr_fun he p

private theorem rankOneSplit_spec :
    IsSplitting (S K) (SL2.reductive K) (rankOneSplit K) := by
  refine ⟨rankOneSplit_rational K, ?_⟩
  intro q x hx
  obtain ⟨p, rfl⟩ := (SL2.cohomology K).surjective x
  have hp := (SL2.cohomology_degree K q p).mp hx
  rw [rankOneSplit_apply]
  have hf := SL2.tate_raises K (Local.homogeneous_origin hp)
  refine ⟨hf, ?_⟩
  exact congrArg (SL2.reductive K).extSymbol
    (((S K).orderSumEquiv_nat q _ hf).trans (SL2.graded_homogeneous K hp).symm)

/-- Under the polynomial presentations the actual splitting of Theorem A
sends u and v to the Tate classes of b and c, respectively. -/
theorem example7_4_splitting (p : SL2.P K) :
    PhaseTwo.splitting (SL2.reductive K) (SL2.cohomology K p) = SL2.tate K p := by
  rw [(PhaseTwo.theoremA_splitting (SL2.reductive K)).unique
    (PhaseTwo.splitting_spec _) (rankOneSplit_spec K)]
  exact rankOneSplit_apply K p

end
end PhaseTwo.Manuscript
