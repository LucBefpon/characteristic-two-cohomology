import PhaseTwo.OrbitFieldSplitData
import PhaseTwo.HeightTowerAction
import CharTwo.BaseAction
import CharTwo.ScalarDescent

/-! # Geometric reducedness and stability may be tested in a larger field -/

namespace PhaseTwo.OrbitFieldSplit
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.AlgebraAction
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 600000
variable {K A B L C : Type} [Field K] [CommRing A] [Algebra K A] {G : AffineGroup K A}
    [Field L] [Algebra K L] [CommRing B] [Algebra K B] [CommRing C] [Algebra L C]
    {j : B →+* C} {X : G.AlgebraAction B} {Y : (G.extendField L).AlgebraAction C}
    {S : ↥X.lieInvariants →+ ↥X.lieInvariants}
open HeightField
variable {M U : Type} [Field M] [Algebra K M] [Algebra L M] [IsScalarTower K L M]
    [CommRing U] [Algebra M U] {i : B →+* U} (w : Scalar.Extends K M i)
    {Z : (G.extendField M).AlgebraAction U}

theorem map_tower (h : Scalar.Extends K L j) (I : Ideal B) :
    (I.map j).map (intermediate h w) = I.map i := by
  have he : (intermediate h w).comp j = i :=
    RingHom.ext fun b => intermediate_ground h w b
  rw [Ideal.map_map,he]

theorem tower_mem (h : Scalar.Extends K L j) {I : Ideal B} {y : C} :
    intermediate h w y ∈ I.map i ↔ y ∈ I.map j := by
  rw [← map_tower w h]
  exact (intermediate_extends h w).map_mem_iff

/-- Preserve every restriction ideal that becomes reduced and stable
over a further extension of L, for the original operator S. -/
theorem Simultaneous.above (h : Simultaneous X j Y S)
    (hz : ∀ b, Z.ρ (i b) = w.coactionMap A (X.ρ b))
    {I : Ideal B} (hi : (I.map i).IsRadical)
    (hs : ∀ g, ∀ y ∈ I.map i, Z.act g y ∈ I.map i)
    (x : X.lieInvariants) (hx : x.val ∈ I) : (S x).val ∈ I := by
  refine h.preserves I ?_ ?_ x hx
  · rintro y ⟨n,hn⟩
    apply (tower_mem w h.scalar).mp
    exact hi ⟨n,by rw [← map_pow]; exact (tower_mem w h.scalar).mpr hn⟩
  intro g y hy
  have e := compare_elevate h.scalar w (h.scalar.coaction_of_point X Y h.compatible) hz g y
  rw [act_rep,act_rep] at e
  apply (tower_mem w h.scalar).mp
  rw [← e]
  exact hs _ _ ((tower_mem w h.scalar).mpr hy)
end
end PhaseTwo.OrbitFieldSplit
