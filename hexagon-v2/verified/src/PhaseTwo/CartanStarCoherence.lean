import PhaseTwo.CartanStarField

/-! # Identity and composition for the canonical comparisons of weights, labels and orbits -/
namespace PhaseTwo.CartanStar
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag.Data CharTwo.Lattice
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 700000

open Isomorphism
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

variable {N : Type} [Field N] [Algebra K N] [Algebra N L] [IsScalarTower K N L]
    {F'' : ((G.extendField N).extendField L).Flag} {d'' : F''.Data}

section
omit [CharP E 2] [CharP M 2]
theorem compareWeights_self : compareWeights red F F = LinearEquiv.refl ℤ F.P := by
  let s := (red.extendField E).extendField L
  let i := identity ((G.extendField E).extendField L)
  have h := i.pullWeights_comp s F F i s F (bridge G E E L) (fun x =>
    (G.towerIso E L).hom_point x)
  unfold i at h
  rw [pullWeights_id] at h
  exact h

theorem compareLabels_self (j : d.Λ) : compareLabels red d d j = j := by
  apply Subtype.ext
  rw [compare_val,compareWeights_self]
  rfl

theorem compareWeights_trans (a : F''.P) :
    compareWeights red F F' (compareWeights red F' F'' a) = compareWeights red F F'' a := by
  let s := (red.extendField M).extendField L
  let t := (red.extendField N).extendField L
  have h := (bridge G E M L).pullWeights_comp s F F' (bridge G M N L) t F''
    (bridge G E N L) (fun x => congrArg (G.towerIso N L).hom.point
      ((G.towerIso M L).inv_point ((G.towerIso E L).inv.point x)).symm)
  exact DFunLike.congr_fun h.symm a

theorem compareLabels_trans (j : d''.Λ) :
    compareLabels red d d' (compareLabels red d' d'' j) = compareLabels red d d'' j := by
  apply Subtype.ext
  rw [compare_val,compare_val,compare_val,compareWeights_trans]

end
variable [CharP N 2] {P'' : ℕ → Submodule K R} (w : WeightBlock.Chart X J P'' d'')
    {ρ'' : (splitTorus N F''.rank).Hom (G.extendField N).frobeniusTwist}
    (hs'' : UpperField.Matches F'' ρ'')
    [FiniteDimensional K E] [FiniteDimensional K M] [FiniteDimensional K N]
    [Normal K E] [Normal K M] [Normal K N] [Normal K L]

omit [CharP M 2] [CharP N 2] [FiniteDimensional K M] [FiniteDimensional K N] [Normal K M] [Normal K N] in
theorem compareIndices_self (a : (u.system red hs).Index) :
    compareIndices u u red hs hs a = a := by
  obtain ⟨j,rfl⟩ := (u.system red hs).index_onto a
  rw [compareIndices_apply,compareLabels_self]

theorem compareIndices_trans (a : (w.system red hs'').Index) :
    compareIndices u v red hs hs' (compareIndices v w red hs' hs'' a) =
      compareIndices u w red hs hs'' a := by
  obtain ⟨j,rfl⟩ := (w.system red hs'').index_onto a
  rw [compareIndices_apply,compareIndices_apply,compareIndices_apply,compareLabels_trans]

end
end PhaseTwo.CartanStar
