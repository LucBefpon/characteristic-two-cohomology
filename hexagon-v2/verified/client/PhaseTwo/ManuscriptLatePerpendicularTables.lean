import PhaseTwo.ManuscriptLatePerpendicularDiagram
import PhaseTwo.ManuscriptLateTypes

/-! # Theorem 12.6, the four printed perpendicular systems

Use the highest root in each E type and the highest short root
in F₄. Indexing of the ambient nodes starts at zero.
-/
namespace PhaseTwo.ManuscriptLate.Perpendicular
noncomputable section
open CharTwo.DegreeTable
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 6000

def E6 : Slice typeE6 (typeA 5) where
  a := ofList 6 [1,2,2,3,2,1]
  j := 1
  pos := by
    apply typeE6.cascade_valid.subset
    change _ ∈ toFinsetOfList 6 cascadeE6L
    exact mem_toFinsetOfList.mpr ⟨[1,2,2,3,2,1],by decide,rfl⟩
  pair := by
    intro i
    rw [cartanPair_unitVec_left]
    fin_cases i <;> decide
  f := ![0,2,3,4,5]
  inj := by decide
  image := by decide
  entries := by decide

def E7 : Slice typeE7 (typeD 6 (by decide)) where
  a := ofList 7 [2,2,3,4,3,2,1]
  j := 0
  pos := by
    apply typeE7.cascade_valid.subset
    change _ ∈ toFinsetOfList 7 cascadeE7L
    exact mem_toFinsetOfList.mpr ⟨[2,2,3,4,3,2,1],by decide,rfl⟩
  pair := by
    intro i
    rw [cartanPair_unitVec_left]
    fin_cases i <;> decide
  f := ![6,5,4,3,2,1]
  inj := by decide
  image := by decide
  entries := by decide

def E8 : Slice typeE8 typeE7 where
  a := ofList 8 [2,3,4,6,5,4,3,2]
  j := 7
  pos := by
    apply typeE8.cascade_valid.subset
    change _ ∈ toFinsetOfList 8 cascadeE8L
    exact mem_toFinsetOfList.mpr ⟨[2,3,4,6,5,4,3,2],by decide,rfl⟩
  pair := by
    intro i
    rw [cartanPair_unitVec_left]
    fin_cases i <;> decide
  f := ![0,1,2,3,4,5,6]
  inj := by decide
  image := by decide
  entries := by decide

def F4 : Slice typeF4 (typeB 3) where
  a := ofList 4 [1,2,3,2]
  j := 3
  pos := by
    change _ ∈ toFinsetOfList 4 treeF4.toRoots
    exact mem_toFinsetOfList.mpr ⟨[1,2,3,2],by decide,rfl⟩
  pair := by
    intro i
    rw [cartanPair_unitVec_left]
    fin_cases i <;> decide
  f := ![0,1,2]
  inj := by decide
  image := by decide
  entries := by decide

end
end PhaseTwo.ManuscriptLate.Perpendicular
