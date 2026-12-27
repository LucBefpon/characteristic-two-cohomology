import PhaseTwo.FrobeniusActionGradedField

/-! # The height conversion, with jointly compatible rational actions -/

noncomputable section
namespace PhaseTwo.FrobeniusAction
open CharTwo CharTwo.AffineGroup
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 850000

variable {K A B R S : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
    [CommRing B] [Algebra K B] [CommRing R] [Algebra K R] [CommRing S] [Algebra K S]
    {G : AffineGroup K A} {H : AffineGroup K B}
open HeightField HeightGraded

variable [Algebra.FiniteType K A] {X : G.AlgebraAction R} {U : G.frobeniusTwist.AlgebraAction R}

theorem induced_pair (s : G.Smooth)
    (hx : X.Over U G.relativeFrobenius (AlgHom.id K R))
    {J : Increasing K R} (hs : Stable J X) :
    ∃ (Y : G.AlgebraAction J.Gr) (V : G.frobeniusTwist.AlgebraAction J.Gr),
      J.Induced X Y ∧ J.Induced U V ∧ Y.Over V G.relativeFrobenius (AlgHom.id K J.Gr) := by
  obtain ⟨Y,hY⟩ := induced_exists hs
  obtain ⟨V,hV⟩ := induced_exists ((stable_filtration s hx J).mpr hs)
  exact ⟨Y,V,hY,hV,@gr_factor K A R _ _ _ _ _ _ G J X U Y V hx hY hV⟩

theorem height_pair (red : G.Reductive)
    (hx : X.Over U G.relativeFrobenius (AlgHom.id K R)) :
    let J := half (height red X)
    ∃ (Y : G.AlgebraAction J.Gr) (V : G.frobeniusTwist.AlgebraAction J.Gr),
      J.Induced X Y ∧ J.Induced U V ∧ Y.Over V G.relativeFrobenius (AlgHom.id K J.Gr) :=
  induced_pair red.smooth hx (half_stable (show Stable (height red X) X from
    fun m z hz u => HeightField.height_stable red X m u z hz))

theorem height_conversion [IsAlgClosed K] (red : G.Reductive) {F : G.Flag} (d : F.Data)
    (hf : Representation.FactorsFrobenius X.rep)
    (hx : X.Over U G.relativeFrobenius (AlgHom.id K R)) :
    let J := half (height red X)
    let P := d.heightFiltration (X.untwist red.smooth hf)
    ∃ (Y : G.AlgebraAction J.Gr) (V : G.frobeniusTwist.AlgebraAction J.Gr)
      (W : G.AlgebraAction P.Gr) (hg : Representation.FactorsFrobenius Y.rep),
      J.Induced X Y ∧ J.Induced U V ∧ P.Induced (X.untwist red.smooth hf) W ∧
      Y.Over V G.relativeFrobenius (AlgHom.id K J.Gr) ∧
      RationalIso (Y.untwist red.smooth hg) W (heightEquiv red d X hf) ∧
      ∀ (T : Type) [CommRing T] [Algebra K T] (p : J.Gr →ₐ[K] T)
        (q : P.Gr →ₐ[K] Untwist K T),
        q.comp (heightEquiv red d X hf).toAlgHom = Untwist.forward p →
        ∀ g : G.frobeniusTwist.Point T,
        (W.point q (G.untwistPoint T g)).comp (heightEquiv red d X hf).toAlgHom =
          Untwist.forward (V.point p g) := by
  obtain ⟨Y,V,hY,hV,hfV⟩ := height_pair red hx
  have hs : Stable (d.heightFiltration (X.untwist red.smooth hf)) (X.untwist red.smooth hf) :=
    fun _ _ hz u => d.W_rational _ (G.separating_of_smooth red.smooth) hz u
  obtain ⟨W,hW⟩ := induced_exists hs
  have hg := gr_factors (G := G) (R := R) red.smooth hx hY
  refine ⟨Y,V,W,hg,hY,hV,hW,hfV,heightEquiv_rational red d X hf hg hY hW,?_⟩
  intro T _ _ p q hq g
  exact grEquiv_point (height_layers red d X hf) red.smooth hf hx hY hV hW p q hq g

end PhaseTwo.FrobeniusAction
