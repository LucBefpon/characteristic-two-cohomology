import PhaseTwo.ManuscriptTableSp
import CharTwo.ExampleSp4Roots
import CharTwo.ExampleSp4Reductive

/-! # §9, specialization to the matrix group Sp₄ -/
namespace PhaseTwo.ManuscriptTable
noncomputable section
open CharTwo CharTwo.Lattice CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Extension.WeylInvolutions
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 800000

universe v

open CharTwo.Sp4

namespace Sp

/-- Read the two coordinates of the diagonal torus. -/
def diagCoordinates : Lattice 2 ≃ₗ[ℤ] (ℤ × ℤ) where
  toFun x := (x 0,x 1)
  invFun x := ![x.1,x.2]
  left_inv x := by funext i; fin_cases i <;> rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable (K : Type) [Field K] [CharP K 2] [IsAlgClosed K]

/-- The roots here are the positive tangent roots of the concrete
symplectic matrix group for the standard flag. -/
def concrete : Based (stdData K) where
  coord := diagCoordinates
  positive x := by
    have he : (stdData K).roots.image diagCoordinates = positives := by
      change ({α₁,α₂,α₁₂,α₂₁} : Finset (Lattice 2)).image diagCoordinates = positives
      decide
    rw [← he,Finset.mem_image]
    exact ⟨fun h => ⟨_,h,rfl⟩,fun ⟨_,h,e⟩ => diagCoordinates.injective e ▸ h⟩

/-- The three rows with the explicit simple roots and fundamental
weights of the matrix group. -/
theorem sp4_table :
    Table.{v} (Sp4.reductive K) (concrete K) ∧
    Entry.{v} (Sp4.reductive K) (stdData K) (concrete K).long {α₂} 3 1 0 0 4 3 {ω₁} ∧
    Entry.{v} (Sp4.reductive K) (stdData K) (concrete K).short {α₁} 3 1 1 0 4 4 {ω₂} ∧
    Entry.{v} (Sp4.reductive K) (stdData K) w0Equiv ∅ 4 2 0 0 6 4 {ω₁,ω₂} := by
  have t := table.{v} (Sp4.reductive K) (concrete K)
  exact ⟨t,t.long,t.short,t.longest⟩

end Sp

end
end PhaseTwo.ManuscriptTable
