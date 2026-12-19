import CharTwo.SymbolOrbitRanksMinus
import CharTwo.SymbolOrbitRanksGeometric
import CharTwo.SymbolPGLIndex

/-! # The two arrows interchange ranks under SL₂ → PGL₂

Both opposition quotients have order two. On the simply connected form
the root row vanishes, while on the adjoint form the coroot column vanishes.
These tests use the respective integral tori and all choices of chart.
-/

noncomputable section
namespace CharTwo
set_option autoImplicit false
open AffineGroup

variable {K : Type} [Field K] [CharP K 2] [IsAlgClosed K]
  (L : Type) [Field L] [CharP L 2]

namespace SL2
variable {F : (group K).Flag} (d : F.Data)

theorem orbit_row_zero : d.orbitAlpha L = 0 := by
  apply LinearMap.ext
  intro x
  funext i
  rw [d.orbitAlpha_apply]
  have hi := d.recursion.subset i.property
  rw [roots,Finset.mem_singleton] at hi
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [hi,Pi.add_apply,Int.cast_add,← two_mul,show (2 : L) = 0 by simp,zero_mul,zero_mul]

theorem orbit_arrow_ranks :
    d.t₀ = 0 ∧ d.f = 1 ∧ Nat.card (d.Γ ⧸ d.orbitImage) = 2 ∧
      Module.finrank L (LinearMap.range (d.orbitPsi L)) = 1 ∧
      Module.finrank L (LinearMap.range (d.orbitAlpha L)) = 0 := by
  obtain ⟨ht,hr,hf⟩ := d.orbit_minus (longest d)
  rw [(rank d).1] at hr hf
  have hw := d.orbit_involutive (reductive K)
  have h := (d.index_geometry (reductive K)).2.orbit_cascade_rank hw L
  rw [orbit_row_zero,LinearMap.range_zero,finrank_bot,ht,hr] at h
  rw [orbit_row_zero,LinearMap.range_zero,finrank_bot,hw.orbit_index,hf,pow_one]
  exact ⟨ht,rfl,rfl,by omega,rfl⟩

end SL2

namespace PGL2
attribute [local instance] finite_type
variable {F : (group K).Flag} (d : F.Data)

theorem coroot_even (i : Fin F.rank) : ∃ m : ℤ, d.coroot (α d) i = m * 2 := by
  let v : F.P := Pi.single i 1
  have hv : d.degree v = d.coroot (α d) i := by
    rw [Flag.Data.degree,η,Lattice.pair,Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
    · rw [show v i = 1 by simp [v],one_mul]
    · intro j _ hj
      rw [show v j = 0 from Pi.single_eq_of_ne hj _,zero_mul]
  obtain ⟨m,hm⟩ := primitive d v
  refine ⟨m,?_⟩
  rw [← hv,hm,Flag.Data.degree,Lattice.smul_pair]
  exact congrArg (m * ·) (degree_α d)

theorem orbit_column_zero : d.orbitPsi L = 0 := by
  apply LinearMap.ext
  intro x
  funext i
  rw [d.orbitPsi_apply]
  refine Finset.sum_eq_zero fun j _ => ?_
  have hj := d.recursion.subset j.property
  rw [roots,Finset.mem_singleton] at hj
  obtain ⟨m,hm⟩ := coroot_even d i
  rw [hj,hm,Int.cast_mul,Int.cast_ofNat,show (2 : L) = 0 by simp,mul_zero,zero_mul]

theorem orbit_arrow_ranks :
    d.t₀ = 0 ∧ d.f = 1 ∧ Nat.card (d.Γ ⧸ d.orbitImage) = 2 ∧
      Module.finrank L (LinearMap.range (d.orbitPsi L)) = 0 ∧
      Module.finrank L (LinearMap.range (d.orbitAlpha L)) = 1 := by
  obtain ⟨ht,hr,hf⟩ := d.orbit_minus (longest d)
  rw [(rank d).1] at hr hf
  have hw := d.orbit_involutive (reductive K)
  have h := (d.index_geometry (reductive K)).2.orbit_cascade_rank hw L
  rw [orbit_column_zero,LinearMap.range_zero,finrank_bot,ht,hr] at h
  rw [orbit_column_zero,LinearMap.range_zero,finrank_bot,hw.orbit_index,hf,pow_one]
  exact ⟨ht,rfl,rfl,rfl,by omega⟩

end PGL2
end CharTwo
