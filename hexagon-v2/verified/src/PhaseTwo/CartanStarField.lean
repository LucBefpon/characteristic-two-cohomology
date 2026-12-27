import PhaseTwo.CartanStarGround
import PhaseTwo.CartanStarFixed

/-! # The field of a geometric label is independent of the splitting extension -/
namespace PhaseTwo.CartanStar
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag.Data CharTwo.Lattice
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 700000

open IntermediateField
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

variable [IsGalois K E] [IsGalois K M] [Normal K L]

theorem compare_field (j : d'.Λ) :
    ((v.system red hs').field j).map (IsScalarTower.toAlgHom K M L) =
      ((u.system red hs).field (compareLabels red d d' j)).map (IsScalarTower.toAlgHom K E L) := by
  apply IntermediateField.ext
  intro x
  rw [embedded_field v red hs',embedded_field u red hs]
  apply and_congr_right
  intro _
  apply forall_congr'
  intro σ
  rw [compare_val,← compare_based,(compareWeights red F F').injective.eq_iff]

def compareField (j : d'.Λ) : (v.system red hs').field j ≃ₐ[K]
    (u.system red hs).field (compareLabels red d d' j) :=
  let p := ((v.system red hs').field j).equivMap (IsScalarTower.toAlgHom K M L)
  let q := ((u.system red hs).field (compareLabels red d d' j)).equivMap
    (IsScalarTower.toAlgHom K E L)
  (p.trans (equivOfEq (compare_field u v red hs hs' j))).trans q.symm

theorem compareField_apply (j : d'.Λ) (x : (v.system red hs').field j) :
    algebraMap E L (compareField u v red hs hs' j x).val = algebraMap M L x.val := by
  let p := ((v.system red hs').field j).equivMap (IsScalarTower.toAlgHom K M L)
  let q := ((u.system red hs).field (compareLabels red d d' j)).equivMap
    (IsScalarTower.toAlgHom K E L)
  exact congrArg Subtype.val (q.apply_symm_apply (equivOfEq (compare_field u v red hs hs' j) (p x)))

theorem compareField_unique (j : d'.Λ) (e : (v.system red hs').field j ≃ₐ[K]
    (u.system red hs).field (compareLabels red d d' j))
    (h : ∀ x, algebraMap E L (e x).val = algebraMap M L x.val) :
    e = compareField u v red hs hs' j := by
  apply AlgEquiv.ext
  intro x
  apply Subtype.ext
  exact (algebraMap E L).injective ((h x).trans (compareField_apply u v red hs hs' j x).symm)

end
end PhaseTwo.CartanStar
