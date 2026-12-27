import PhaseTwo.Splitting
import CharTwo.CentralInvariants
import CharTwo.RationalPullback
import CharTwo.SymbolIndexWeights
import CharTwo.DerivedScalarAction

/-!
# Rational actions factored through relative Frobenius

The full linear dual of the coordinate algebra surjects onto the dual of
the twist. As a result equivariance and stability are detected before
factoring, including over finite and imperfect fields.
-/

noncomputable section
namespace PhaseTwo.FrobeniusAction
open CharTwo CharTwo.AffineGroup
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 850000

variable {K A B R S : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
    [CommRing B] [Algebra K B] [CommRing R] [Algebra K R] [CommRing S] [Algebra K S]
    {G : AffineGroup K A} {H : AffineGroup K B}

theorem twist_id (G : AffineGroup K A) :
    (Hom.id G).frobeniusTwist = Hom.id G.frobeniusTwist := by
  apply Hom.ext
  apply Relative.ext K A
  intro a
  rw [Hom.frobeniusTwist_pull_gen]
  rfl

theorem twist_comp {T : AffineGroup K R} (f : G.Hom H) (g : H.Hom T) :
    (g.comp f).frobeniusTwist = g.frobeniusTwist.comp f.frobeniusTwist := by
  apply Hom.ext
  apply Relative.ext K R
  intro a
  rw [Hom.frobeniusTwist_pull_gen,Hom.comp_pull,Hom.comp_pull,
    Hom.frobeniusTwist_pull_gen,Hom.frobeniusTwist_pull_gen]

theorem dual_square (f : G.Hom H) (u : G.Dual) :
    f.frobeniusTwist.dual (G.relativeFrobenius.dual u) =
      H.relativeFrobenius.dual (f.dual u) := by
  have ht := congrArg Hom.dual f.frobeniusTwist_comp_relativeFrobenius
  rw [Hom.dual_comp,Hom.dual_comp] at ht
  exact DFunLike.congr_fun ht u

variable {X : G.AlgebraAction R} {U : G.frobeniusTwist.AlgebraAction R}

theorem dual_action (h : X.Over U G.relativeFrobenius (AlgHom.id K R)) (u : G.Dual) (r : R) :
    U.rep.action (G.relativeFrobenius.dual u) r = X.rep.action u r :=
  (AlgebraAction.over_action.mp h u r).symm

variable [Algebra.FiniteType K A]

theorem stable_iff (s : G.Smooth) (hx : X.Over U G.relativeFrobenius (AlgHom.id K R))
    (P : Submodule K R) :
    (∀ u : G.frobeniusTwist.Dual, ∀ a ∈ P, U.rep.action u a ∈ P) ↔
      ∀ u : G.Dual, ∀ a ∈ P, X.rep.action u a ∈ P := by
  constructor
  · intro h u a ha
    rw [← dual_action hx]
    exact h _ a ha
  intro h u a ha
  obtain ⟨u,rfl⟩ := G.relativeFrobenius.dual_surjective (G.relativeFrobenius_injective s) u
  rw [dual_action hx]
  exact h u a ha

theorem equivariant_iff {Y : G.AlgebraAction S} {V : G.frobeniusTwist.AlgebraAction S}
    (s : G.Smooth) (hx : X.Over U G.relativeFrobenius (AlgHom.id K R))
    (hy : Y.Over V G.relativeFrobenius (AlgHom.id K S)) (f : R →ₐ[K] S) :
    U.Equivariant V f ↔ X.Equivariant Y f := by
  rw [AlgebraAction.equivariant_action,AlgebraAction.equivariant_action]
  constructor
  · intro h u r
    rw [← dual_action hx,← dual_action hy,h]
  intro h u r
  obtain ⟨u,rfl⟩ := G.relativeFrobenius.dual_surjective (G.relativeFrobenius_injective s) u
  rw [dual_action hx,dual_action hy,h]

theorem over_iff {Y : H.AlgebraAction S} {V : H.frobeniusTwist.AlgebraAction S}
    (s : G.Smooth) (hx : X.Over U G.relativeFrobenius (AlgHom.id K R))
    (hy : Y.Over V H.relativeFrobenius (AlgHom.id K S)) (π : G.Hom H) (f : S →ₐ[K] R) :
    U.Over V π.frobeniusTwist f ↔ X.Over Y π f := by
  refine ⟨fun h => AlgebraAction.over_action.mpr ?_,fun h => h.frobeniusTwist s hx hy⟩
  intro u a
  rw [← dual_action hx,← dual_action hy,← dual_square,AlgebraAction.over_action.mp h]

end PhaseTwo.FrobeniusAction
