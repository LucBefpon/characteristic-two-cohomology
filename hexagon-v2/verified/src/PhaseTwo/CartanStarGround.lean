import PhaseTwo.CartanStarCompareOrbit
import PhaseTwo.CartanIntrinsic

/-! # Independence of the ground-field decomposition with its explicit geometric labels -/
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

variable [FiniteDimensional K E] [FiniteDimensional K M] [IsGalois K E] [IsGalois K M]
    [Normal K L]

theorem compare_ground (j : d'.Λ) :
    (u.system red hs).projection ((u.system red hs).index (compareLabels red d d' j)) =
      (v.system red hs').projection ((v.system red hs').index j) := by
  apply LinearMap.ext
  intro x
  apply GaloisProjection.one_injective (K := K) L
  dsimp only
  rw [ground_tensor,ground_tensor]
  symm
  apply Finset.sum_bij (fun k _ => compareLabels red d d' k)
  · exact fun k hk => (compare_orbit u v red hs hs' k j).mpr hk
  · exact fun _ _ _ _ h => (compareLabels red d d').injective h
  · intro i hi
    obtain ⟨k,rfl⟩ := (compareLabels red d d').surjective i
    exact ⟨k,(compare_orbit u v red hs hs' k j).mp hi,rfl⟩
  intro k _
  rw [compare_geometric u v red hs hs']

theorem compare_projection (a : (v.system red hs').Index) :
    (u.system red hs).projection (compareIndices u v red hs hs' a) =
      (v.system red hs').projection a := by
  obtain ⟨i,rfl⟩ := (v.system red hs').index_onto a
  rw [compareIndices_apply,compare_ground u v red hs hs']

theorem compare_label (a : (v.system red hs').Index) :
    u.labels red hs (compareIndices u v red hs hs' a) = v.labels red hs' a :=
  Subtype.ext (compare_projection u v red hs hs' a)

theorem compare_piece (a : (v.system red hs').Index) :
    (u.system red hs).piece (compareIndices u v red hs hs' a) =
      (v.system red hs').piece a :=
  congrArg LinearMap.range (compare_projection u v red hs hs' a)

theorem compare_label_iff (i : d.Λ) (j : d'.Λ) :
    u.labels red hs ((u.system red hs).index i) =
      v.labels red hs' ((v.system red hs').index j) ↔
    ∃ σ : L ≃ₐ[K] L, based red F σ i.val = compareWeights red F F' j.val := by
  rw [← compare_label u v red hs hs',compareIndices_apply,
    (u.labels red hs).injective.eq_iff,index_iff u red hs,compare_val]

end
end PhaseTwo.CartanStar
