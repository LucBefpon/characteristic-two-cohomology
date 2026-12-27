import PhaseTwo.COrderNested

/-!
# Naturality of the restricted splitting and the associated graded isomorphism
-/
namespace PhaseTwo.Orbit
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.AlgebraAction
open CharTwo.AstraSprint.Orbit CharTwo.AstraSprint.Lines
open CharTwo.Symbol CharTwo.Extension.FaceData CharTwo.Extension.TangentAndRees
open CharTwo.ExtensionA204.FaceAndDoubleRees
open scoped TensorProduct
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 200000
variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K]
    [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
    {G : AffineGroup K A} {red : G.Reductive} {x y z : Null G}

def grRestriction (red : G.Reductive) (h : coneIdeal x ≤ coneIdeal y) :
    Gr (orderAtOne red x) →ₐ[K] Gr (orderAtOne red y) :=
  mapGrAlg (groupRestriction red h) fun q b hb =>
    (groupRestriction_strict red h q _).mpr ⟨b,hb,rfl⟩

theorem grRestriction_term (red : G.Reductive) (h : coneIdeal x ≤ coneIdeal y)
    (q : ℕ) (b : groupRing red x) (hb : b ∈ orderAtOne red x q) :
    grRestriction red h (term _ q b hb) =
      term (orderAtOne red y) q (groupRestriction red h b)
        ((groupRestriction_strict red h q _).mpr ⟨b,hb,rfl⟩) :=
  mapGrAlg_term _ _ hb

theorem grRestriction_gr (red : G.Reductive) (h : coneIdeal x ≤ coneIdeal y) (z : G.GrT) :
    grRestriction red h (fromGr red x z) = fromGr red y z := by
  induction z using gr_induction G.F with
  | zero => simp only [map_zero]
  | add a b ha hb => simp only [map_add,ha,hb]
  | hom q a ha => rw [fromGr_term,fromGr_term,grRestriction_term]; rfl

theorem grRestriction_rational (h : coneIdeal x ≤ coneIdeal y)
    {X : G.AlgebraAction (Gr (orderAtOne red x))}
    {Y : G.AlgebraAction (Gr (orderAtOne red y))}
    (hX : InducedOrder red x X) (hY : InducedOrder red y Y) :
    X.Equivariant Y (grRestriction red h) := by
  apply equivariant_action.mpr
  intro u z
  induction z using gr_induction (orderAtOne red x) with
  | zero => simp only [map_zero]
  | add a b ha hb => simp only [map_add,ha,hb]
  | hom q a ha =>
    rw [grRestriction_term,hX,hY,grRestriction_term]
    exact term_congr _ (Equivariant.on_rep (groupRestriction_rational red h) u a)

theorem actualSymbols_natural (red : G.Reductive) (h : coneIdeal x ≤ coneIdeal y)
    (z : Gr (orderAtOne red x)) :
    actualSymbols red y (grRestriction red h z) = lieRestriction red h (actualSymbols red x z) := by
  obtain ⟨a,rfl⟩ := fromGr_surj red x z
  rw [grRestriction_gr,fromGr_square,fromGr_square,lieRestriction_ext]

theorem RestrictedSplitting.natural (h : coneIdeal x ≤ coneIdeal y)
    {e : lieRing red x ≃ₐ[K] groupRing red x} {f : lieRing red y ≃ₐ[K] groupRing red y}
    (he : RestrictedSplitting red x e) (hf : RestrictedSplitting red y f)
    (a : lieRing red x) :
    f (lieRestriction red h a) = groupRestriction red h (e a) := by
  obtain ⟨b,rfl⟩ := fromExt_surj red x a
  rw [lieRestriction_ext,he.ext_square,hf.ext_square,groupRestriction_tate]

theorem restrictions_surjective (red : G.Reductive) (h : coneIdeal x ≤ coneIdeal y) :
    Function.Surjective (lieRestriction red h) ∧ Function.Surjective (groupRestriction red h) ∧
      Function.Surjective (grRestriction red h) := by
  refine ⟨fun a => ?_,fun a => ?_,fun a => ?_⟩
  · obtain ⟨b,rfl⟩ := fromExt_surj red y a
    exact ⟨_,lieRestriction_ext red h b⟩
  · obtain ⟨b,rfl⟩ := fromTate_surj red y a
    exact ⟨_,groupRestriction_tate red h b⟩
  obtain ⟨b,rfl⟩ := fromGr_surj red y a
  exact ⟨_,grRestriction_gr red h b⟩

theorem restrictions_trans (red : G.Reductive) (h : coneIdeal x ≤ coneIdeal y)
    (k : coneIdeal y ≤ coneIdeal z) :
    (lieRestriction red k).comp (lieRestriction red h) = lieRestriction red (h.trans k) ∧
    (groupRestriction red k).comp (groupRestriction red h) = groupRestriction red (h.trans k) ∧
    (grRestriction red k).comp (grRestriction red h) = grRestriction red (h.trans k) := by
  refine ⟨AlgHom.ext fun a => ?_,AlgHom.ext fun a => ?_,AlgHom.ext fun a => ?_⟩
  · obtain ⟨b,rfl⟩ := fromExt_surj red x a
    rw [AlgHom.comp_apply,lieRestriction_ext,lieRestriction_ext,lieRestriction_ext]
  · obtain ⟨b,rfl⟩ := fromTate_surj red x a
    rw [AlgHom.comp_apply,groupRestriction_tate,groupRestriction_tate,groupRestriction_tate]
  obtain ⟨b,rfl⟩ := fromGr_surj red x a
  rw [AlgHom.comp_apply,grRestriction_gr,grRestriction_gr,grRestriction_gr]

end
end PhaseTwo.Orbit
