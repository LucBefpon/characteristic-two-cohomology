import PhaseTwo.CAlgebra

/-!
# Rational restriction of symbols to orbit closures

The original grading is the grading on the derived Ext algebra, and
the original order is that of the Tate presentation. The descended
filtration is the order in the full coordinate ring of the closure.
-/
namespace PhaseTwo.Orbit
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.AlgebraAction
open CharTwo.AstraSprint.Orbit CharTwo.AstraSprint.Lines
open CharTwo.Symbol CharTwo.Extension.FaceData CharTwo.Extension.TangentAndRees
open CharTwo.ExtensionA204.FaceAndDoubleRees
open scoped TensorProduct
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K]
    [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
    {G : AffineGroup K A} {red : G.Reductive} {x y z : Null G}

abbrev onLieRing (red : G.Reductive) (x : Null G) :=
  firstAction (lieAct red x) red.smooth

abbrev onGroupRing (red : G.Reductive) (x : Null G) :=
  firstAction (groupAction red x) red.smooth

def fromExt (red : G.Reductive) (x : Null G) : G.FirstExt →ₐ[K] lieRing red x :=
  (cupL red x).comp G.barExt.symm.toAlgHom

theorem fromExt_bar (red : G.Reductive) (x : Null G) (v : G.H) :
    fromExt red x (G.barExt v) = cupL red x v := by
  rw [fromExt,AlgHom.comp_apply,AlgEquiv.coe_toAlgHom,AlgEquiv.symm_apply_apply]

theorem fromExt_val (red : G.Reductive) (x : Null G) (a : G.FirstExt) :
    (fromExt red x a).val = quotient x.property (evalExt red a) := by
  obtain ⟨v,rfl⟩ := G.barExt.surjective a
  rw [fromExt_bar,cupL_apply,evalExt_apply,red.extEvaluation_bar]
  rfl

theorem fromExt_surj (red : G.Reductive) (x : Null G) : Function.Surjective (fromExt red x) :=
  (cupL_surj red x).comp G.barExt.symm.surjective

theorem fromTate_surj (red : G.Reductive) (x : Null G) : Function.Surjective (fromTate red x) :=
  fun b => by
    obtain ⟨a,rfl⟩ := cupG_surj red x b
    exact ⟨splitting red (G.barExt a),rfl⟩

theorem fromExt_rational (red : G.Reductive) (x : Null G) :
    G.extAction.Equivariant (onLieRing red x) (fromExt red x) := by
  have h : G.cupAction.Equivariant (onLieRing red x) (cupL red x) :=
    equivariant_of_points (G.separating_of_smooth red.smooth) (fun g v => (cupL_equiv red x g v).symm)
  apply equivariant_action.mpr
  intro u a
  obtain ⟨v,rfl⟩ := G.barExt.surjective a
  rw [fromExt_bar,G.ext_action,fromExt_bar]
  exact h.on_rep _ _

theorem fromTate_rational (red : G.Reductive) (x : Null G) :
    G.tateAction.Equivariant (onGroupRing red x) (fromTate red x) := by
  apply equivariant_action.mpr
  intro u a
  apply Subtype.ext
  change (groupRing red x).val ((onGroupRing red x).rep.action u _) = _
  rw [← Equivariant.on_rep (first_equivariant _ _)]
  change (groupAction red x).rep.action u (groupRes red x (G.evalT a)) =
    groupRes red x (G.evalT (G.tateAction.rep.action u a))
  rw [Equivariant.on_rep (group_model red x).equiv,Equivariant.on_rep (G.evalT_rational red.smooth)]

theorem RestrictedSplitting.ext_square {e : lieRing red x ≃ₐ[K] groupRing red x}
    (he : RestrictedSplitting red x e) (a : G.FirstExt) :
    e (fromExt red x a) = fromTate red x (splitting red a) := by
  obtain ⟨v,rfl⟩ := G.barExt.surjective a
  rw [fromExt_bar,he.descends]
  rfl

def fromGr (red : G.Reductive) (x : Null G) : G.GrT →ₐ[K] Gr (orderAtOne red x) :=
  mapGrAlg (fromTate red x) (tate_filtered red x)

theorem fromGr_term (red : G.Reductive) (x : Null G) {q : ℕ} {a : G.T} (ha : a ∈ G.F q) :
    fromGr red x (term G.F q a ha) =
      term (orderAtOne red x) q (fromTate red x a) (tate_filtered red x q a ha) :=
  mapGrAlg_term _ _ ha

theorem fromGr_square (red : G.Reductive) (x : Null G) (z : G.GrT) :
    actualSymbols red x (fromGr red x z) = fromExt red x (red.extSymbol z) := by
  induction z using gr_induction G.F with
  | zero => simp only [map_zero]
  | add a b ha hb => simp only [map_add,ha,hb]
  | hom n a ha =>
    rw [fromGr_term]
    exact Subtype.ext ((actualSymbols_term red x n a ha).trans (fromExt_val _ _ _).symm)

theorem fromGr_surj (red : G.Reductive) (x : Null G) : Function.Surjective (fromGr red x) := by
  intro z
  obtain ⟨a,ha⟩ := fromExt_surj red x (actualSymbols red x z)
  refine ⟨red.extSymbol.symm a,(actualSymbols red x).injective ?_⟩
  rw [fromGr_square,AlgEquiv.apply_symm_apply,ha]

end
end PhaseTwo.Orbit
