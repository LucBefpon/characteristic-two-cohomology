import PhaseTwo.FrobeniusActionConvert
import PhaseTwo.FrobeniusActionComparison

/-! # A rational Frobenius factorization passes to Rees rings and their quotients -/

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
variable {J : Increasing K R}
    {X : G.AlgebraAction R} {U : G.frobeniusTwist.AlgebraAction R}
    {Y : G.AlgebraAction J.Gr} {V : G.frobeniusTwist.AlgebraAction J.Gr}

theorem rees_factor (hx : X.Over U G.relativeFrobenius (AlgHom.id K R))
    {Z : G.AlgebraAction J.rees} {W : G.frobeniusTwist.AlgebraAction J.rees}
    (hZ : ReesInduced J X Z) (hW : ReesInduced J U W) :
    Z.Over W G.relativeFrobenius (AlgHom.id K J.rees) := by
  apply AlgebraAction.over_action.mpr
  intro u z
  apply rees_ext
  intro m
  change (Z.rep.action u z).val.coeff m =
    (W.rep.action (G.relativeFrobenius.dual u) z).val.coeff m
  rw [hZ,hW,dual_action hx]

theorem gr_factor (hx : X.Over U G.relativeFrobenius (AlgHom.id K R))
    (hY : J.Induced X Y) (hV : J.Induced U V) :
    Y.Over V G.relativeFrobenius (AlgHom.id K J.Gr) := by
  apply AlgebraAction.over_action.mpr
  intro u z
  change Y.rep.action u z = V.rep.action (G.relativeFrobenius.dual u) z
  induction z using J.induction with
  | zero => rw [map_zero,map_zero]
  | add x y hx hy => rw [map_add,map_add,hx,hy]
  | hom m x =>
    obtain ⟨hy,ey⟩ := hY m x u
    obtain ⟨hv,ev⟩ := hV m x (G.relativeFrobenius.dual u)
    rw [ey,ev]
    exact congrArg (J.term m) (Subtype.ext (dual_action hx u x.val).symm)

variable [Algebra.FiniteType K A]

theorem gr_factors (s : G.Smooth) (hx : X.Over U G.relativeFrobenius (AlgHom.id K R))
    (hY : J.Induced X Y) : Representation.FactorsFrobenius Y.rep := by
  have h : Stable J X := fun m z hz u => (hY m ⟨z,hz⟩ u).choose
  obtain ⟨W,hW⟩ := induced_exists ((stable_filtration s hx J).mpr h)
  have hw := @gr_factor K A R _ _ _ _ _ _ G J X U Y W hx hY hW
  exact (Y.frobenius_factor_iff s).mpr ⟨W,hw,fun _ ht => factor_unique (G := G) (R := J.Gr) (X := Y) s ht hw⟩

end PhaseTwo.FrobeniusAction
