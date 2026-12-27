import PhaseTwo.CartanStarIndependent

/-! # The geometric permutation comparison on orbit indices and ground projections -/
namespace PhaseTwo.CartanStar
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag.Data CharTwo.Lattice
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 700000

open Algebra.TensorProduct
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


omit [CharP M 2] in
theorem ground_tensor [FiniteDimensional K E] [IsGalois K E] (i : d.Λ) (x : R) :
    (1:L) ⊗ₜ[K] ((u.system red hs).projection ((u.system red hs).index i) x) =
      ∑ j ∈ (u.system red hs).orbit i, geometricProjection u j ((1:L) ⊗ₜ[K] x) := by
  rw [GaloisBlock.System.projection_index]
  have h := congrArg (fun z => cancelBaseChange K E L L R ((1:L) ⊗ₜ[E] z))
    ((u.system red hs).ground_tmul i x).symm
  simp only [cancelBaseChange_tmul,one_smul,GaloisBlock.System.block,LinearMap.sum_apply,
    TensorProduct.tmul_sum,map_sum] at h
  rw [h]
  apply Finset.sum_congr rfl
  intro j _
  have he := geometric_apply u j ((1:L) ⊗ₜ[E] ((1:E) ⊗ₜ[K] x))
  rw [cancelBaseChange_tmul,one_smul,LinearMap.baseChange_tmul] at he
  exact he.symm

variable [Normal K E] [Normal K M]
theorem compare_move (σ : L ≃ₐ[K] L) (j : d'.Λ) :
    compareLabels red d d' ((v.system red hs').move (σ.restrictNormal M) j) =
      (u.system red hs).move (σ.restrictNormal E) (compareLabels red d d' j) := by
  apply Subtype.ext
  rw [compare_val,← based_restrict v red hs',← based_restrict u red hs,
    compare_val,compare_based]

variable [FiniteDimensional K E] [FiniteDimensional K M] [Normal K L]
theorem compare_orbit (i j : d'.Λ) :
    compareLabels red d d' i ∈ (u.system red hs).orbit (compareLabels red d d' j) ↔
      i ∈ (v.system red hs').orbit j := by
  rw [orbit_iff u red hs,orbit_iff v red hs']
  apply exists_congr
  intro σ
  rw [compare_val,compare_val,← compare_based,(compareWeights red F F').injective.eq_iff]

theorem compare_index (i j : d'.Λ) :
    (u.system red hs).index (compareLabels red d d' i) =
        (u.system red hs).index (compareLabels red d d' j) ↔
      (v.system red hs').index i = (v.system red hs').index j := by
  rw [GaloisBlock.System.index_iff,GaloisBlock.System.index_iff,compare_orbit u v red hs hs']

def compareIndices : (v.system red hs').Index ≃ (u.system red hs).Index where
  toFun a := (u.system red hs).index (compareLabels red d d' ((v.system red hs').choose a))
  invFun a := (v.system red hs').index ((compareLabels red d d').symm ((u.system red hs).choose a))
  left_inv a := by
    refine Eq.trans ?_ ((v.system red hs').index_choose a)
    apply (compare_index u v red hs hs' _ _).mp
    rw [AddEquiv.apply_symm_apply,GaloisBlock.System.index_choose]
  right_inv a := by
    refine Eq.trans ?_ ((u.system red hs).index_choose a)
    conv_rhs => rw [← (compareLabels red d d').apply_symm_apply ((u.system red hs).choose a)]
    apply (compare_index u v red hs hs' _ _).mpr
    rw [GaloisBlock.System.index_choose]

theorem compareIndices_apply (i : d'.Λ) :
    compareIndices u v red hs hs' ((v.system red hs').index i) =
      (u.system red hs).index (compareLabels red d d' i) := by
  exact (compare_index u v red hs hs' _ i).mpr ((v.system red hs').index_choose _)

end
end PhaseTwo.CartanStar
