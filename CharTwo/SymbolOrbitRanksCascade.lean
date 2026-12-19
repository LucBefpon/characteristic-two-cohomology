import CharTwo.SymbolOrbitRanksKernel

/-! # The two cascade arrows and the numerical rank defect -/

noncomputable section
namespace CharTwo.AffineGroup.Flag.Data
set_option autoImplicit false
open Matrix
variable {K A : Type} [Field K] [CommRing A] [Algebra K A] {G : AffineGroup K A}
  {F : G.Flag} (d : F.Data)

theorem orbitPsi_rank (L : Type) [Field L] [CharP L 2] :
    Module.finrank L (LinearMap.range (d.orbitPsi L)) =
      Module.finrank (ZMod 2) (LinearMap.range (d.orbitPsi (ZMod 2))) :=
  OrbitLattice.rank_mod_two d.orbitCorootZ L

theorem orbitAlpha_rank (L : Type) [Field L] [CharP L 2] :
    Module.finrank L (LinearMap.range (d.orbitAlpha L)) =
      Module.finrank (ZMod 2) (LinearMap.range (d.orbitAlpha (ZMod 2))) :=
  OrbitLattice.rank_mod_two d.orbitRootZ L

namespace Expansion
variable {d} (e : d.Expansion) (hw : d.InvolutiveLongest)
include e hw

theorem orbit_cascade_rank (L : Type) [Field L] [CharP L 2] :
    Module.finrank L (LinearMap.range (d.orbitPsi L)) +
      Module.finrank L (LinearMap.range (d.orbitAlpha L)) = d.r + d.t₀ := by
  rw [d.orbitPsi_rank L,d.orbitAlpha_rank L]
  have hk := OrbitLattice.lift_kernel d.orbitCorootZ d.orbitRootZ (e.orbit_diagonal hw)
  have hr := (OrbitLattice.rank_sum_iff (d.orbitAlpha (ZMod 2))
    (d.orbitPsi (ZMod 2))).mpr hk
  rw [Module.finrank_pi,Fintype.card_coe,e.rank hw,e.orbit_torus_rank hw] at hr
  exact hr

theorem orbit_kernel (L : Type) [Field L] [CharP L 2] :
    LinearMap.ker (d.orbitPsi L) ≤ LinearMap.range (d.orbitAlpha L) := by
  rw [← OrbitLattice.rank_sum_iff,e.orbit_cascade_rank hw,Module.finrank_pi,
    Fintype.card_coe,e.rank hw,e.orbit_torus_rank hw]

theorem orbit_rank_le : d.t₀ ≤ d.r := by
  have hb := LinearMap.finrank_range_le (d.orbitPsi (ZMod 2))
  rw [Module.finrank_pi,Fintype.card_coe,e.rank hw] at hb
  rw [← e.orbit_torus_rank hw (ZMod 2)]
  exact (Submodule.finrank_mono (LinearMap.range_comp_le_range _ _)).trans hb

theorem orbit_defect : d.f + d.t₀ = d.r := Nat.sub_add_cancel (e.orbit_rank_le hw)

theorem orbit_dimension : d.N + d.t₀ = d.D - d.f := by
  have := e.orbit_defect hw
  unfold D
  omega

end Expansion
end CharTwo.AffineGroup.Flag.Data
