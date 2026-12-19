import CharTwo.SymbolOrbitRanksDefect

/-! # Negative opposition gives the full torus rank as defect -/

noncomputable section
namespace CharTwo.AffineGroup.Flag.Data
set_option autoImplicit false
open Matrix
variable {K A : Type} [Field K] [CommRing A] [Algebra K A] {G : AffineGroup K A}
  {F : G.Flag} (d : F.Data)
open OrbitLattice

variable (hn : ∀ x, d.w₀ x = -x)
include hn

theorem orbitImage_minus : d.orbitImage = doubles d.Γ := by
  apply le_antisymm _ d.doubles_le_orbitImage
  intro x hx
  obtain ⟨a,ha⟩ := (d.mem_orbitImage x).mp hx
  rw [hn,sub_neg_eq_add] at ha
  rw [← d.doubles_comap]
  exact (mem_doubles F.P x.val).mpr ⟨a,ha.symm⟩

theorem orbitOpp_minus : d.orbitOpp (ZMod 2) = 0 := by
  apply LinearMap.ext
  intro y
  obtain ⟨a,rfl⟩ := reduce_surjective y
  exact (d.orbitOpp_cast (ZMod 2) a).trans ((reduce_zero _).mpr
    ⟨a,by rw [hn,sub_neg_eq_add]⟩)

theorem orbit_minus : d.t₀ = 0 ∧ d.r = F.rank ∧ d.f = F.rank := by
  have hΓ : d.Γ = ⊤ := top_unique (fun x _ => (d.mem_Γ x).mpr (by rw [hn,neg_neg]))
  have hr : d.r = F.rank := by
    rw [r,hΓ,finrank_top,Module.finrank_pi,Fintype.card_fin]
  have ht : d.t₀ = 0 := by rw [t₀,d.orbitOpp_minus hn,LinearMap.range_zero,finrank_bot]
  exact ⟨ht,hr,by rw [f,ht,hr,Nat.sub_zero]⟩

end CharTwo.AffineGroup.Flag.Data
