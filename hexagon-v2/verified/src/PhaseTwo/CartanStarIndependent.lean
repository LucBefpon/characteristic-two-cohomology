import PhaseTwo.CartanStarMatch

/-! # Geometric projections agree for arbitrary charts and splitting fields -/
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

omit [CharP E 2] in
include hs' in
theorem match_identity (j : d'.Λ)
    {x : L ⊗[K] R} (hx : x ∈ (J (d.height (compareLabels red d d' j).val)).baseChange L)
    (he : ∀ t, test X L ((G.towerIso E L).inv.point (F.T.τ t)) x =
      (character (compareLabels red d d' j).val t : L)^2 • x) :
    geometricProjection v j x = x := by
  apply geometric_separate v
  intro k
  by_cases h : k = j
  · subst k; exact geometric_idem v j x
  rw [geometric_orthogonal v h,match_vanish v red hs' _ k
    (fun hk => h ((compareLabels red d d').injective hk)) hx he]

include hs hs' in
/-- The same linear projector over the common geometric field, with no
normality, finiteness or containment condition on the two splitting fields. -/
theorem compare_geometric (j : d'.Λ) :
    geometricProjection u (compareLabels red d d' j) = geometricProjection v j := by
  apply LinearMap.ext
  intro y
  apply geometric_separate u
  intro i
  obtain ⟨x,hx,hn,he⟩ := geometric_highest u red hs i
  have hm : x ∈ (J (d.height i.val)).baseChange L := hx ▸ geometric_layer u i x
  refine detect u red hs i hx hn _ _
    (geometric_commutes u red _) (geometric_commutes v red _)
    (geometric_preserves u _) (geometric_preserves v _) ?_ y
  by_cases h : compareLabels red d d' j = i
  · subst i
    exact hx.trans (match_identity v red hs' j hm he).symm
  rw [match_vanish v red hs' i j h hm he]
  exact (congrArg (geometricProjection u _) hx.symm).trans (geometric_orthogonal u h x)

end
end PhaseTwo.CartanStar
