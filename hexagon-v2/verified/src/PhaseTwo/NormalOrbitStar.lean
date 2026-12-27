import PhaseTwo.NormalOrbitStarHighest
import PhaseTwo.CartanStarComparison

/-! # Ground indices as absolute star orbits of ordinary highest weights -/

namespace PhaseTwo.NormalOrbit
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag.Data CharTwo.Lattice
open scoped TensorProduct Classical
set_option autoImplicit false
set_option maxHeartbeats 700000

open Isotypic HeightKernel GaloisLayer
open IsotypicStar (rise)
variable {K E L A M N : Type} [Field K] [Field E] [Algebra K E]
    [Field L] [CharP L 2] [Algebra E L] [Algebra K L] [IsScalarTower K E L] [IsAlgClosed L]
    [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
    [AddCommGroup M] [Module K M] [AddCommGroup N] [Module E N]
    {H : AffineGroup K A} {V : H.Representation M}
    {W : (H.extendField E).Representation N}
    {F : ((H.extendField E).extendField L).Flag} {d : F.Data}
    {ρ : (splitTorus E F.rank).Hom (H.extendField E)}
    {m : ℤ} {s : Split d W m} {P Q : Submodule K M}
    {a : Decomposition V P Q} (redH : H.Reductive) (hs : ∀ t, (ρ.scalarExtension L).point (UpperField.parameter E t) = F.T.τ t)
    (g : Grouped (identity (H.extendField E)) s a)


open HeightConjugate GaloisAction
section
variable {K L A M : Type} [Field K] [Field L] [Algebra K L] [CommRing A] [Algebra L A]
    [AddCommGroup M] [Module L M] {Y : AffineGroup L A} {F : Y.Flag}
    {σ : L ≃ₐ[K] L} (w : HeightConjugate.Move σ Y)
    {g : Y.Point L} (c : (Isomorphism.inner g).Alignment (w.flag F) F)

theorem align_test (π : Y.Point L →* Module.End L M)
    (a : F.P) (x : M)
    (hx : ∀ t, π ((w.flag F).T.τ t) x = (character a t : L) • x)
    (t : TorusPoints L F.rank) :
    π (F.T.τ t) (π g⁻¹ x) = (character (c.e.symm a) t : L) • π g⁻¹ x := by
  rw [c.push t]
  change π ((conjugate g).point _) (π g⁻¹ x) = _
  rw [conjugate_at,← mul_apply_eq_comp,← map_mul,mul_inv_cancel_right,map_mul,
    mul_apply_eq_comp,hx,map_smul,character_pull]
  rfl

end

omit [CharP L 2] [IsAlgClosed L] [Algebra.FiniteType K A] in
theorem moved_weight (σ : L ≃ₐ[K] L) {b : F.P} {x : L ⊗[K] M} (hw : FullWeight V F b x) :
    FullWeight V ((CartanStar.move H E σ).flag F) b (σ.toLinearMap.rTensor M x) := by
  intro t
  obtain ⟨t,rfl⟩ := (torusMap σ).surjective t
  rw [Move.flag_chart,CartanStar.move_point,(H.towerIso E L).inv_point,
    transfer_test,hw,Isotypic.Grouped.tensor_smul,character_map]
  rfl

theorem exists_correction (V : H.Representation M)
    (F : ((H.extendField E).extendField L).Flag) (σ : L ≃ₐ[K] L) :
    ∃ k : (H.extendField L).Point L, ∀ (b : F.P) (x : L ⊗[K] M), FullWeight V F b x →
      FullWeight V F (CartanStar.based redH F σ b)
        (test V L k (σ.toLinearMap.rTensor M x)) := by
  obtain ⟨k,⟨w⟩⟩ := Isomorphism.inner_alignment ((redH.extendField E).extendField L)
    ((CartanStar.move H E σ).flag F) F
  refine ⟨(H.towerIso E L).inv.point k⁻¹,fun b x hw => ?_⟩
  rw [CartanStar.based_eq redH F w]
  exact align_test (CartanStar.move H E σ) w
    ((test V L).comp (H.towerIso E L).inv.point) b _ (moved_weight σ hw)

include redH hs in
theorem star {τ : E ≃ₐ[K] E} {σ : L ≃ₐ[K] L}
    (h : ∀ b, σ (algebraMap E L b) = algebraMap E L (τ b)) (i : s.support) :
    (g.action τ i).val.val = CartanStar.based redH F σ i.val.val := by
  obtain ⟨x,hx,hn,hw⟩ := cell_highest redH hs g i
  obtain ⟨k,hk⟩ := exists_correction redH a.pair.layer F σ
  have hz : σ.toLinearMap.rTensor _ x ≠ 0 := by
    intro he
    exact hn ((σ.toLinearEquiv.rTensor (Piece P Q)).injective (he.trans (map_zero _).symm))
  exact (cell_top redH hs g
    (cell_stable g _ (cell_permute g h hx) k) (test_ne _ k hz) (hk i.val.val x hw)
      (by rw [CartanStar.based_height,s.height _ i.property])).symm

include redH hs in
theorem index_iff [Normal K E] [Normal K L] (i j : s.support) :
    g.index i = g.index j ↔ ∃ σ : L ≃ₐ[K] L, CartanStar.based redH F σ i.val.val = j.val.val := by
  rw [eq_comm,g.orbit]
  constructor
  · rintro ⟨τ,rfl⟩
    exact ⟨τ.liftNormal L,(star redH hs g (τ.liftNormal_commutes L) i).symm⟩
  rintro ⟨σ,he⟩
  exact ⟨σ.restrictNormal E,Subtype.ext (Subtype.ext
    ((star redH hs g (fun b => (σ.restrictNormal_commutes E b).symm) i).trans he))⟩

end
end PhaseTwo.NormalOrbit
