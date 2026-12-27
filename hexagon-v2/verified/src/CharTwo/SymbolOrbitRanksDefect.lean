import CharTwo.SymbolOrbitRanksQuotient

/-! # The defect is the base-two logarithm of the integral opposition index -/

noncomputable section
namespace CharTwo.AffineGroup.Flag.Data
set_option autoImplicit false
open Matrix
variable {K A : Type} [Field K] [CommRing A] [Algebra K A] {G : AffineGroup K A}
  {F : G.Flag} (d : F.Data)

namespace InvolutiveLongest
variable {d} (hw : d.InvolutiveLongest)
include hw

theorem opposition_rank_le : d.t₀ ≤ d.r := by
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
  exact Nat.le_of_dvd (by positivity) ⟨_,(d.orbit_index_mul hw).symm⟩

theorem orbit_index : Nat.card (d.Γ ⧸ d.orbitImage) = 2 ^ d.f := by
  apply Nat.mul_left_cancel (by positivity : 0 < 2 ^ d.t₀)
  rw [d.orbit_index_mul hw,← pow_add,f,Nat.add_sub_of_le hw.opposition_rank_le]

theorem orbit_finite : Finite (d.Γ ⧸ d.orbitImage) := by
  apply Nat.finite_of_card_ne_zero
  rw [hw.orbit_index]
  positivity

theorem orbit_subgroup_index : d.orbitImage.toAddSubgroup.index = 2 ^ d.f := hw.orbit_index

theorem orbit_log_index : d.f = Nat.log 2 d.orbitImage.toAddSubgroup.index := by
  rw [hw.orbit_subgroup_index,Nat.log_pow (by decide : 1 < 2)]

theorem orbit_full_iff : d.f = 0 ↔ d.orbitImage = ⊤ := by
  rw [← Submodule.toAddSubgroup_eq_top,← AddSubgroup.index_eq_one,hw.orbit_subgroup_index,
    Nat.pow_eq_one]
  simp

theorem orbit_surjective_iff :
    d.f = 0 ↔ LinearMap.range (LinearMap.id - d.w₀.toLinearMap) = d.Γ := by
  rw [hw.orbit_full_iff,← d.orbitImage_map hw]
  exact (Submodule.map_injective_of_injective d.Γ.subtype_injective).eq_iff.symm.trans
    (by rw [Submodule.map_top,Submodule.range_subtype])

end InvolutiveLongest
end CharTwo.AffineGroup.Flag.Data
