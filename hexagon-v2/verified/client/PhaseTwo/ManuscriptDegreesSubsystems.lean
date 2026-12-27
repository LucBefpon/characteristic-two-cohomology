import PhaseTwo.ManuscriptDegreesExceptional

/-! # The exceptional cascade strings and actual perpendicular root sets -/

namespace PhaseTwo.ManuscriptDegrees
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Lattice CharTwo.DegreeTable
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 950000
set_option synthInstance.maxHeartbeats 120000

set_option maxRecDepth 6000

def insertA5 (x : Fin 5 → ℤ) : Fin 6 → ℤ := ![x 0,0,x 1,x 2,x 3,x 4]
def insertA3 (x : Fin 3 → ℤ) : Fin 6 → ℤ := ![0,0,x 0,x 1,x 2,0]
def insertA1 (x : Fin 1 → ℤ) : Fin 6 → ℤ := ![0,0,0,x 0,0,0]

theorem perpendicular_E6 :
    let S₁ := typeE6.posRoots.filter (fun b => typeE6.pair b ![1,2,2,3,2,1] = 0)
    let S₂ := S₁.filter (fun b => typeE6.pair b ![1,0,1,1,1,1] = 0)
    let S₃ := S₂.filter (fun b => typeE6.pair b ![0,0,1,1,1,0] = 0)
    S₁ = (typeA 5).posRoots.image insertA5 ∧
    S₂ = (typeA 3).posRoots.image insertA3 ∧
    S₃ = (typeA 1).posRoots.image insertA1 := by
  decide

theorem subdiagrams_E6 :
    (∀ i j : Fin 5, typeE6.C (![0,2,3,4,5] i) (![0,2,3,4,5] j) = (typeA 5).C i j) ∧
    (∀ i j : Fin 3, typeE6.C (![2,3,4] i) (![2,3,4] j) = (typeA 3).C i j) ∧
    typeE6.C 3 3 = (typeA 1).C 0 0 := by
  decide

theorem cascade_G2 : typeG2.cascade = {![3,2],![1,0]} := by decide

theorem coroots_E8 :
    typeE8.cascade.image typeE8.coroot = insert ![2,3,4,6,5,4,3,2]
      ((typeE7.cascade.image typeE7.coroot).image appendZeroE7) := by
  rw [typeE7_cascade_coroots]
  decide

end
end PhaseTwo.ManuscriptDegrees
