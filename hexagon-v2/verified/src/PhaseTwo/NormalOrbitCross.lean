import PhaseTwo.NormalOrbitStar
import PhaseTwo.IsotypicStarCross

/-! # Geometric maps between costandard blocks over two splitting fields -/
namespace PhaseTwo.NormalOrbit
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag.Data CharTwo.Lattice
open scoped TensorProduct Classical
set_option autoImplicit false
set_option maxHeartbeats 700000

open NormalSplit
variable {E D L A B : Type} [Field E] [Field D] [Field L] [Algebra E L] [Algebra D L]
    [CharP L 2] [IsAlgClosed L]
    [CommRing A] [Algebra E A] [Algebra.FiniteType E A]
    [CommRing B] [Algebra D B] [Algebra.FiniteType D B]
    {Y : AffineGroup E A} {Z : AffineGroup D B}
    {F : (Y.extendField L).Flag} {F' : (Z.extendField L).Flag} {d : F.Data} {d' : F'.Data}
    {a : F.P} {b : F'.P}
    {ρ : (splitTorus E F.rank).Hom Y}
    {ρ' : (splitTorus D F'.rank).Hom Z}
    {U : Y.Representation (induced d a)}
    {W : Z.Representation (induced d' b)}

theorem induced_cross_zero (r : Y.Reductive) (r' : Z.Reductive)
    (hs : ∀ t, (ρ.scalarExtension L).point (UpperField.parameter E t) = F.T.τ t) (hs' : ∀ t, (ρ'.scalarExtension L).point (UpperField.parameter D t) = F'.T.τ t)
    (hU : U.TestMap Y.leftRegular.rep (induced d a).subtype)
    (hW : W.TestMap Z.leftRegular.rep (induced d' b).subtype)
    (i : (Y.extendField L).Isomorphism (Z.extendField L))
    (hh : d.height a ≤ d'.height b) (hn : i.pullWeights (r'.extendField L) F F' b ≠ a)
    (T : (L ⊗[E] induced d a) →ₗ[L] L ⊗[D] induced d' b)
    (he : ∀ g x, T (test U L g x) = test W L (i.hom.point g) (T x)) :
    T = 0 := by
  let p := sections_equiv hs r d a
  let q := sections_equiv hs' r' d' b
  let S : d.nabla a →ₗ[L] d'.nabla b :=
    (sections d' b).comp (T.comp p.symm.toLinearMap)
  have h0 : S = 0 := by
    apply IsotypicStar.cross_zero (d.orderSectionData (r.extendField L)) (r'.extendField L) i hh hn
    intro g x
    obtain ⟨x,rfl⟩ := p.surjective x
    have hp : inducedAct d.weights a g (p x) = p (test U L g x) := (sections_act hU g x).symm
    rw [hp]
    change sections d' b (T (p.symm (p _))) =
      inducedAct d'.weights b _ (sections d' b (T (p.symm (p _))))
    rw [p.symm_apply_apply,p.symm_apply_apply,he,test_apply,sections_act hW]
  apply LinearMap.ext
  intro x
  apply q.injective
  have hv := LinearMap.congr_fun h0 (p x)
  change q (T (p.symm (p x))) = 0 at hv
  rw [p.symm_apply_apply] at hv
  exact hv.trans (map_zero q).symm

end
end PhaseTwo.NormalOrbit
