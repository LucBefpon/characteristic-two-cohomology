import PhaseTwo.CharacterStarTorus
import PhaseTwo.CartanStarNatural

/-! # An automorphism over the splitting field acts trivially on every weight -/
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
variable [Algebra.FiniteType K A] [CharP E 2] [CharP L 2] [IsAlgClosed L] (red : H.Reductive)
    {F : ((H.extendField E).extendField L).Flag}
    {ρ : (splitTorus E F.rank).Hom (H.extendField E).frobeniusTwist}
    (hs : UpperField.Matches F ρ)

include hs red h

theorem fixed_positive : ((move H E σ).flag F).plus = F.plus := by
  let r := (red.extendField E).extendField L
  obtain ⟨d⟩ := F.data_exists r
  let w := move H E σ
  let sep := ((H.extendField E).extendField L).separating_of_smooth r.smooth
  have he : (w.flag F).T = F.T := fixed_torus h red hs
  rw [((w.data sep d).halves r).1,(d.halves r).1]
  exact congrArg (fun T => AffineGroup.Torus.half T d.twiceRho) he

open Isomorphism

theorem fixed_lattice : based red F σ = LinearEquiv.refl ℤ F.P := by
  let Y := (H.extendField E).extendField L
  let r := (red.extendField E).extendField L
  let w := move H E σ
  obtain ⟨g,⟨c⟩⟩ := inner_alignment r (w.flag F) F
  have hc : c.e = LinearEquiv.refl ℤ F.P := by
    rw [← inner_weights w r c]
    apply pullWeights_unique _ _ _ _ _ (g := 1)
    · intro x
      change _ ↔ (1 : Y.Point L)⁻¹*x*1 ∈ _
      rw [inv_one,one_mul,mul_one,fixed_positive h red hs]
    intro t
    change (1 : Y.Point L)⁻¹*(w.flag F).T.τ t*1 = _
    rw [inv_one,one_mul,mul_one]
    have he : (w.flag F).T = F.T := fixed_torus h red hs
    rw [he]
    exact congrArg F.T.τ (funext fun k => (character_unit t k).symm)
  rw [based_eq red F c,hc]
  rfl

omit h in
theorem same_lattice {τ : L ≃ₐ[K] L}
    (he : ∀ x : E, σ (algebraMap E L x) = τ (algebraMap E L x)) :
    based red F σ = based red F τ := by
  have ht : ∀ x : E, (τ⁻¹ * σ) (algebraMap E L x) = algebraMap E L x := by
    intro x
    rw [AlgEquiv.mul_apply,he]
    exact τ.symm_apply_apply _
  apply LinearEquiv.ext
  intro a
  apply (based red F τ⁻¹).injective
  rw [← based_mul,← based_mul,inv_mul_cancel,based_one,fixed_lattice ht red hs]
  rfl

end
end PhaseTwo.CharacterStar
