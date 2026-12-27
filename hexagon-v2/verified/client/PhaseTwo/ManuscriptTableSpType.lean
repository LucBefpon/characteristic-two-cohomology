import PhaseTwo.ManuscriptTableSpRoots
import CharTwo.DegreeTableC
import CharTwo.DegreeTableBridge

/-! # §9, the type C₂ input from the ambient group and its Cartan matrix -/
namespace PhaseTwo.ManuscriptTable
noncomputable section
open CharTwo CharTwo.Lattice CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Extension.WeylInvolutions
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {K A : Type} [Field K] [CommRing A] [Algebra K A] {G : AffineGroup K A}
    {F : G.Flag} {d : F.Data} {w : F.P ≃ₗ[ℤ] F.P} {a : F.P}

namespace Sp

open CharTwo.DegreeTable

/-- Columns in the fundamental weight basis, followed by passage to
e₁,e₂ coordinates. -/
def diagonal : (Fin 2 → ℤ) ≃ₗ[ℤ] (ℤ × ℤ) where
  toFun v := (v 0 + v 1,v 1)
  invFun v := ![v.1-v.2,v.2]
  left_inv v := by funext i; fin_cases i <;> simp
  right_inv v := by simp
  map_add' v u := by apply Prod.ext <;> simp; ring
  map_smul' k v := by apply Prod.ext <;> simp; ring

def rootCoordinates (x : Fin 2 → ℤ) : ℤ × ℤ :=
  diagonal (fun j => cartanPair (typeC 2).C x (unitVec j))

theorem positive_chart : (typeC 2).posRoots.image rootCoordinates = positives := by decide

variable (ht : HasType d (typeC 2)) (sc : DegreeTable.SimplyConnected ht)

theorem root_coordinates (x : Fin 2 → ℤ) :
    diagonal (sc.weightEquiv (ht.rootMap x)) = rootCoordinates x := by
  apply congrArg diagonal
  exact funext fun j => ht.pair_rootMap_simpleCoroot x j

variable [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] (red : G.Reductive)

/-- The usual Cartan matrix and a simply connected weight lattice give
the diagonal coordinates of the table directly on the given group. -/
def ofType (ht : HasType d (typeC 2)) (sc : DegreeTable.SimplyConnected ht)
    (red : G.Reductive) : Based d where
  coord := sc.weightEquiv.trans diagonal
  positive x := by
    rw [ht.roots_eq red,← positive_chart,Finset.mem_image,Finset.mem_image]
    refine exists_congr fun y => and_congr_right fun _ => ?_
    rw [← root_coordinates ht sc]
    exact ⟨fun h => congrArg (fun z => diagonal (sc.weightEquiv z)) h,
      fun h => sc.weightEquiv.injective (diagonal.injective h)⟩

theorem ofType_simple :
    (ofType ht sc red).α = ht.simple 0 ∧ (ofType ht sc red).β = ht.simple 1 := by
  have hs (i : Fin 2) :
      (ofType ht sc red).coord (ht.simple i) = rootCoordinates (unitVec i) := by
    rw [← ht.rootMap_unitVec]
    exact root_coordinates ht sc _
  constructor
  · apply (ofType ht sc red).coord.injective
    rw [Based.α_eq,hs]
    decide
  apply (ofType ht sc red).coord.injective
  rw [Based.β_eq,hs]
  decide

theorem ofType_weights :
    (ofType ht sc red).ω₁ = sc.omega 0 ∧ (ofType ht sc red).ω₂ = sc.omega 1 := by
  have hs (i : Fin 2) : (ofType ht sc red).coord (sc.omega i) = diagonal (unitVec i) := by
    change diagonal (sc.weightEquiv (sc.omega i)) = _
    apply congrArg diagonal
    funext j
    change Lattice.pair (sc.omega i) (ht.simpleCoroot j) = _
    rw [sc.pair_omega,unitVec]
    simp [eq_comm]
  constructor
  · apply (ofType ht sc red).coord.injective
    rw [Based.ω₁_eq,hs]
    decide
  apply (ofType ht sc red).coord.injective
  rw [Based.ω₂_eq,hs]
  decide

end Sp

end
end PhaseTwo.ManuscriptTable
