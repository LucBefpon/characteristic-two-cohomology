import PhaseTwo.CartanStarAction

/-! # The based Galois action on weights via alignment of positive pairs -/
namespace PhaseTwo.CartanStar
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag.Data CharTwo.Lattice
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 700000

open HeightConjugate GaloisAction
section
variable {K L A M : Type} [Field K] [Field L] [Algebra K L] [CommRing A] [Algebra L A]
    [AddCommGroup M] [Module L M] {Y : AffineGroup L A} {F : Y.Flag}
    {σ : L ≃ₐ[K] L} (w : HeightConjugate.Move σ Y)
    {g : Y.Point L} (c : (Isomorphism.inner g).Alignment (w.flag F) F)

theorem align_test (π : Y.Point L →* Module.End L M)
    (a : F.P) (x : M)
    (hx : ∀ t, π ((w.flag F).T.τ t) x = (character a t : L)^2 • x)
    (t : TorusPoints L F.rank) :
    π (F.T.τ t) (π g⁻¹ x) = (character (c.e.symm a) t : L)^2 • π g⁻¹ x := by
  rw [c.push t]
  change π ((conjugate g).point _) (π g⁻¹ x) = _
  rw [conjugate_at,← mul_apply_eq_comp,← map_mul,mul_inv_cancel_right,map_mul,
    mul_apply_eq_comp,hx,map_smul,character_pull]
  rfl

theorem align_height [Infinite L] (sep : Y.separating) (d : F.Data) (a : F.P) :
    d.height (c.e.symm a) = d.height a := by
  have hh := c.height (w.data sep d) d (c.e.symm a)
  rw [LinearEquiv.apply_symm_apply] at hh
  exact hh.symm

end

variable {K A R : Type} [Field K] [CommRing A] [Algebra K A] [CommRing R] [Algebra K R]
    {G : AffineGroup K A}
variable {E L : Type} [Field E] [Algebra K E] [Field L] [Algebra K L]
    [Algebra E L] [IsScalarTower K E L]
    {τ : E ≃ₐ[K] E} {σ : L ≃ₐ[K] L}
variable (h : ∀ b, σ (algebraMap E L b) = algebraMap E L (τ b))
    {F : ((G.extendField E).extendField L).Flag} (V : G.AlgebraAction R)
include h

theorem transported_weight (a : F.P) (x : E ⊗[K] R)
    (hx : ∀ t, test (HeightField.action E V) L (F.T.τ t) ((1:L) ⊗ₜ[E] x) =
      (character a t : L)^2 • ((1:L) ⊗ₜ[E] x)) (t : TorusPoints L F.rank) :
    test (HeightField.action E V) L (((move G E σ).flag F).T.τ t)
      ((1:L) ⊗ₜ[E] permute τ x) = (character a t : L)^2 • ((1:L) ⊗ₜ[E] permute τ x) := by
  obtain ⟨t,rfl⟩ := (torusMap σ).surjective t
  rw [HeightConjugate.Move.flag_chart,test_move h,hx,lift_smul,lift_tmul h,map_one,
    map_pow,character_map]
  rfl

end
end PhaseTwo.CartanStar
