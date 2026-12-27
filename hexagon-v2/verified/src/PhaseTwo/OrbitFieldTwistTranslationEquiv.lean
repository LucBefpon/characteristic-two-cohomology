import PhaseTwo.OrbitFieldTwistTranslation

/-! # Detecting twisted equivariance on the embedded right-invariant algebra -/

namespace PhaseTwo.OrbitField
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.AlgebraAction
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 820000
variable {K A B : Type} [Field K] [CommRing A] [Algebra K A] {G : AffineGroup K A}
    [CommRing B] [Algebra K B]
open Algebra.TensorProduct Orbit
open OrbitFieldChain


theorem regular_over {H : AffineGroup K B} (f : G.Hom H) :
    G.leftRegular.Over H.leftRegular f f.pull := by
  intro R _ _ p g
  let y : G.Point R := ⟨p⟩
  change (G.leftRegular.point y.eval g).comp f.pull = H.leftRegular.point (f.point y).eval (f.point g)
  rw [G.leftRegular_point,H.leftRegular_point]
  change (f.point (g⁻¹*y)).eval = _
  rw [map_mul,map_inv]

theorem translation_equiv [CharP K 2] [Algebra.FiniteType K A] (s : G.Smooth)
    {V : G.AlgebraAction B} {W : G.frobeniusTwist.AlgebraAction B}
    (hw : V.Over W G.relativeFrobenius (AlgHom.id K B))
    {i : B →ₐ[K] A} (hi : V.Equivariant G.leftRegular i)
    {I : Ideal (Relative.Twist K A)} (e : B ≃ₐ[K] right G.frobeniusTwist I)
    (he : ∀ b, G.relativeFrobenius.pull (e b).val = i b) :
    RationalIso W (translation G.frobeniusTwist I) e := by
  apply rationalIso_of_equivariant
  apply equivariant_action.mpr
  intro u b
  obtain ⟨u,rfl⟩ := G.relativeFrobenius.dual_surjective (G.relativeFrobenius_injective s) u
  apply Subtype.ext
  apply G.relativeFrobenius_injective s
  let J := right G.frobeniusTwist I
  change G.relativeFrobenius.pull
    (J.val ((translation G.frobeniusTwist I).rep.action (G.relativeFrobenius.dual u) (e b))) =
      G.relativeFrobenius.pull (e (W.rep.action (G.relativeFrobenius.dual u) b)).val
  rw [← Equivariant.on_rep (translation_inclusion G.frobeniusTwist I),
    ← over_action.mp (regular_over G.relativeFrobenius),he,FrobeniusAction.dual_action hw]
  exact (congrArg (G.leftRegular.rep.action u) (he b)).trans (hi.on_rep u b)

end
end PhaseTwo.OrbitField
