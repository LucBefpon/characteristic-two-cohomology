import PhaseTwo.CartanStarAction
import PhaseTwo.UpperFieldParam
import PhaseTwo.UpperFieldWeight
import PhaseTwo.UpperFieldFrobenius

/-! # Automorphisms over the splitting field preserve the full torus chart -/
namespace PhaseTwo.CharacterStar
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag.Data CharTwo.Lattice
open scoped TensorProduct Classical
open HeightConjugate CartanStar
set_option autoImplicit false
set_option maxHeartbeats 720000
variable {K A E L : Type} [Field K] [CommRing A] [Algebra K A] {H : AffineGroup K A}
    [Field E] [Algebra K E] [Field L] [Algebra K L] [Algebra E L] [IsScalarTower K E L]
    {σ : L ≃ₐ[K] L} (h : ∀ x : E, σ (algebraMap E L x) = algebraMap E L x)

def over : L →ₐ[E] L := {σ.toRingEquiv.toRingHom with commutes' := h}

include h

theorem move_restrict (g : ((H.extendField E).extendField L).Point L) :
    (H.extendField E).restrictPoint L L ((move H E σ).points g) =
      Point.extend (over h) ((H.extendField E).restrictPoint L L g) := by
  apply Point.ext
  apply AlgHom.ext
  intro a
  have he := move_eval (τ := 1) h g a
  rw [GaloisAction.permute_one] at he
  exact he

variable [Algebra.FiniteType K A] [CharP E 2] [CharP L 2] [IsAlgClosed L] (red : H.Reductive)
    {F : ((H.extendField E).extendField L).Flag}
    {ρ : (splitTorus E F.rank).Hom (H.extendField E).frobeniusTwist}
    (hs : UpperField.Matches F ρ)
include hs red

theorem move_chart (t : TorusPoints L F.rank) :
    (move H E σ).points (F.T.τ t) = F.T.τ (torusMap σ t) := by
  let G := H.extendField E
  let r := red.extendField E
  apply (UpperField.frobTransport r L).points.injective
  rw [UpperField.frob_points,UpperField.frob_points,← hs]
  apply (G.frobeniusTwist.restrictPoint L L).injective
  rw [Hom.scalarExtension_point,move_restrict h,Hom.scalarExtension_point]
  have e := congrArg (G.frobeniusTwist.restrictPoint L L) (hs t)
  rw [Hom.scalarExtension_point,Hom.scalarExtension_point] at e
  change Point.extend (over h) (G.relativeFrobenius.point
    (G.restrictPoint L L (F.T.τ t))) = _
  rw [← e,UpperField.squared,UpperField.squared,
    MulEquiv.apply_symm_apply,MulEquiv.apply_symm_apply]
  change ρ.point (Point.extend (over h) (⟨SplitMap.eval E (t*t)⟩ : (splitTorus E F.rank).Point L)) = _
  rw [UpperField.eval_extend,← map_mul]
  rfl

theorem fixed_torus :
    ((move H E σ).flag F).T = F.T := by
  have he : ((move H E σ).flag F).T.τ = F.T.τ := by
    apply MonoidHom.ext
    intro t
    obtain ⟨t,rfl⟩ := (torusMap σ).surjective t
    rw [Move.flag_chart,move_chart h red hs]
  exact (by
    have hT {n : ℕ} {G : AffineGroup L (L ⊗[E] (E ⊗[K] A))} (T S : G.Torus n)
        (h : T.τ = S.τ) : T = S := by
      cases T
      cases S
      cases h
      rfl
    exact hT _ _ he)

end
end PhaseTwo.CharacterStar
