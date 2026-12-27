import PhaseTwo.FrobeniusActionRational

/-! # Geometric untwisting of the relative group action on the associated graded -/

noncomputable section
namespace PhaseTwo.FrobeniusAction
open CharTwo CharTwo.AffineGroup
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 850000

variable {K A B R S : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
    [CommRing B] [Algebra K B] [CommRing R] [Algebra K R] [CommRing S] [Algebra K S]
    {G : AffineGroup K A} {H : AffineGroup K B}
variable {J : Increasing K R}
    {X : G.AlgebraAction R} {U : G.frobeniusTwist.AlgebraAction R}
    {Y : G.AlgebraAction J.Gr} {V : G.frobeniusTwist.AlgebraAction J.Gr}
variable {P : Increasing K (Untwist K R)}
    (h : ∀ m, P.space m = Untwist.sub (J.space m))
    [Algebra.FiniteType K A] [IsAlgClosed K]
    (s : G.Smooth) (hf : Representation.FactorsFrobenius X.rep)
    (hx : X.Over U G.relativeFrobenius (AlgHom.id K R))
    {W : G.AlgebraAction P.Gr} (hY : J.Induced X Y) (hV : J.Induced U V)
    (hW : P.Induced (X.untwist s hf) W)

def leftTensor (f : R →ₐ[K] S) (A : Type) [CommRing A] [Algebra K A] :
    R ⊗[K] A →ₐ[K] S ⊗[K] A :=
  Algebra.TensorProduct.map f (AlgHom.id K A)

omit [CharP K 2] [Algebra.FiniteType K A] [IsAlgClosed K] in
theorem move_coaction {N : G.AlgebraAction S} {f : R →ₐ[K] S} (t : X.Equivariant N f) (r : R) :
    leftTensor f A (X.ρ r) = N.ρ (f r) :=
  (AlgebraAction.equivariant_iff.mp t r).symm

include hx hY hV hW

theorem grEquiv_point (p : J.Gr →ₐ[K] S) (q : P.Gr →ₐ[K] Untwist K S)
    (hq : q.comp (grEquiv h).toAlgHom = Untwist.forward p) (g : G.frobeniusTwist.Point S) :
    (W.point q (G.untwistPoint S g)).comp (grEquiv h).toAlgHom =
      Untwist.forward (V.point p g) := by
  have hg := gr_factors (G := G) (J := J) (R := R) s hx hY
  have e := grEquiv_rational h s hf hg hY hW
  have hy := @gr_factor K A R _ _ _ _ _ _ G J X U Y V hx hY hV
  rw [e.forward q, hq, Y.untwist_points s hg hy]

theorem grEquiv_tensor (z : J.Gr) :
    G.untwistTensor J.Gr
      (leftTensor (grEquiv h).symm.toAlgHom A
        (W.ρ (grEquiv h (Untwist.of K J.Gr z)))) =
      Untwist.of K _ (V.ρ z) := by
  have hg := gr_factors (G := G) (J := J) (R := R) s hx hY
  have e := grEquiv_rational h s hf hg hY hW
  have hy := @gr_factor K A R _ _ _ _ _ _ G J X U Y V hx hY hV
  rw [move_coaction e.backward]
  simpa only [AlgEquiv.coe_toAlgHom, AlgEquiv.symm_apply_apply] using Y.untwist_coaction s hg hy z

end PhaseTwo.FrobeniusAction
