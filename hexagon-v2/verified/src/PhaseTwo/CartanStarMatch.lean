import PhaseTwo.CartanStarComparison
import PhaseTwo.CartanStarDetect

/-! # A geometric top eigenvector identifies the corresponding summand in every chart -/
namespace PhaseTwo.CartanStar
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag.Data CharTwo.Lattice
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 700000

variable {K A R : Type} [Field K] [CommRing A] [Algebra K A] [CommRing R] [Algebra K R]
    {G : AffineGroup K A}
variable {E L : Type} [Field E] [Algebra K E] [Field L] [Algebra K L]
    [Algebra E L] [IsScalarTower K E L]
variable {M : Type} [Field M] [Algebra K M] [Algebra M L] [IsScalarTower K M L]
    [CharP L 2] [IsAlgClosed L] [Algebra.FiniteType K A]

    {F : ((G.extendField E).extendField L).Flag} {F' : ((G.extendField M).extendField L).Flag}
    {d : F.Data} {d' : F'.Data}
    [CharP E 2] [CharP M 2]
    {X : G.AlgebraAction R} {J : ℤ → Submodule K R} {P P' : ℕ → Submodule K R}
    (u : WeightBlock.Chart X J P d) (v : WeightBlock.Chart X J P' d')
    (red : G.Reductive)
    {ρ : (splitTorus E F.rank).Hom (G.extendField E).frobeniusTwist}
    {ρ' : (splitTorus M F'.rank).Hom (G.extendField M).frobeniusTwist}
    (hs : UpperField.Matches F ρ) (hs' : UpperField.Matches F' ρ')

omit [CharP E 2] [CharP M 2] in
theorem bridge_test (red : G.Reductive) (F : ((G.extendField E).extendField L).Flag)
    (F' : ((G.extendField M).extendField L).Flag) :
    ∃ k : (G.extendField L).Point L, ∀ t,
      (G.towerIso M L).inv.point (F'.T.τ t) =
        k⁻¹ * (G.towerIso E L).inv.point
          (F.T.τ (pullPoints L (compareWeights red F F').symm.toLinearMap t)) * k := by
  let s := (red.extendField M).extendField L
  let i := bridge G E M L
  refine ⟨(G.towerIso M L).inv.point (i.transporter s F F'),fun t => ?_⟩
  rw [(i.matching s F F').push t,i.adjusted_point,map_mul,map_mul,map_inv]
  have ht (g : ((G.extendField E).extendField L).Point L) :
      (G.towerIso M L).inv.point (i.hom.point g) = (G.towerIso E L).inv.point g :=
    (G.towerIso M L).inv_point ((G.towerIso E L).inv.point g)
  rw [ht]
  rfl

omit [CharP E 2] in
include hs' in
theorem match_top (j : d'.Λ) (a : F.P) (hh : d'.height j.val ≤ d.height a)
    {x : L ⊗[K] R} (hx : geometricProjection v j x = x) (hn : x ≠ 0)
    (he : ∀ t, test X L ((G.towerIso E L).inv.point (F.T.τ t)) x =
      (character a t : L)^2 • x) : (compareLabels red d d' j).val = a := by
  obtain ⟨k,hk⟩ := bridge_test red F F'
  let b := (compareWeights red F F').symm a
  have hb : d'.height b = d.height a := by
    let s := (red.extendField M).extendField L
    have ht := ((bridge G E M L).matching s F F').height d d' b
    change d.height (compareWeights red F F' b) = d'.height b at ht
    unfold b at ht
    rw [LinearEquiv.apply_symm_apply] at ht
    exact ht.symm
  have hfix : geometricProjection v j (test X L k⁻¹ x) = test X L k⁻¹ x := by
    rw [← geometric_commutes v red,hx]
  have htest (t : TorusPoints L F'.rank) :
      test X L ((G.towerIso M L).inv.point (F'.T.τ t)) (test X L k⁻¹ x) =
        (character b t : L)^2 • test X L k⁻¹ x := by
    rw [hk,← mul_apply_eq_comp,← map_mul,mul_inv_cancel_right,map_mul,mul_apply_eq_comp,
      he,map_smul,character_pull]
    rfl
  have h := geometric_top v red hs' j (hh.trans_eq hb.symm) hfix
    (test_ne_zero X k⁻¹ hn) htest
  rw [compare_val,← h]
  exact LinearEquiv.apply_symm_apply _ _

omit [CharP E 2] in
include hs' in
theorem match_vanish (i : d.Λ) (j : d'.Λ) (hne : compareLabels red d d' j ≠ i)
    {x : L ⊗[K] R} (hx : x ∈ (J (d.height i.val)).baseChange L)
    (he : ∀ t, test X L ((G.towerIso E L).inv.point (F.T.τ t)) x =
      (character i.val t : L)^2 • x) : geometricProjection v j x = 0 := by
  by_cases hh : d'.height j.val = d.height i.val
  · by_contra hn
    apply hne
    apply Subtype.ext
    apply match_top v red hs' j _ hh.le (geometric_idem v j x) hn
    intro t
    rw [geometric_commutes v red,he,map_smul]
  exact geometric_off v j hh hx

end
end PhaseTwo.CartanStar
