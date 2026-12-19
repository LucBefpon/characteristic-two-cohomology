import CharTwo.SymbolOrbitRanksDefect
import CharTwo.SymbolIndexChoices

/-! # The orbit lattice calculation for every positive pair of a reductive group -/

noncomputable section
namespace CharTwo.AffineGroup.Flag.Data
set_option autoImplicit false
open Matrix
variable {K A : Type} [Field K] [CommRing A] [Algebra K A] {G : AffineGroup K A}
  {F : G.Flag} (d : F.Data)

variable [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] (red : G.Reductive)

include red in
theorem orbit_involutive : d.InvolutiveLongest := by
  let := red.domain
  obtain ⟨rank,hr⟩ := root_structure K G red F d
  exact ((rank.spaces hr).longestRepresentative rank.central).involutive

include red in
/-- All numerical statements here concern only the integral and reduced
lattice maps. Identifying the differentials of the two orbits also requires
the complementary root spaces. -/
theorem orbit_lattice_formula :
    d.orbitImage.map d.Γ.subtype = LinearMap.range (LinearMap.id - d.w₀.toLinearMap) ∧
    Nat.card (d.Γ ⧸ d.orbitImage) = 2 ^ d.f ∧
    d.f = Nat.log 2 d.orbitImage.toAddSubgroup.index ∧
    d.f + d.t₀ = d.r ∧ d.N + d.t₀ = d.D - d.f ∧
    (d.orbitPsi K).comp (d.orbitAlpha K) = ((d.orbitOppZ.map (Int.castRingHom K))ᵀ).mulVecLin ∧
    Module.finrank K (LinearMap.range (d.orbitOpp K)) = d.t₀ ∧
    Module.finrank K (LinearMap.range ((d.orbitPsi K).comp (d.orbitAlpha K))) = d.t₀ ∧
    LinearMap.ker (d.orbitPsi K) ≤ LinearMap.range (d.orbitAlpha K) ∧
    Module.finrank K (LinearMap.range (d.orbitPsi K)) +
      Module.finrank K (LinearMap.range (d.orbitAlpha K)) = d.r + d.t₀ := by
  have hw := d.orbit_involutive red
  have e := (d.index_geometry red).2
  exact ⟨d.orbitImage_map hw,hw.orbit_index,hw.orbit_log_index,e.orbit_defect hw,
    e.orbit_dimension hw,e.orbit_transpose K,d.orbitOpp_rank K,e.orbit_torus_rank hw K,
    e.orbit_kernel hw K,e.orbit_cascade_rank hw K⟩

end CharTwo.AffineGroup.Flag.Data
